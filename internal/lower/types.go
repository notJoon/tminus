package lower

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"maps"

	"github.com/notJoon/tminus/internal/frontend"
	"github.com/notJoon/tminus/internal/ir"
)

var errorType = types.Universe.Lookup("error").Type()

var amd64Sizes = types.SizesFor("gc", "amd64")

// typeTable owns Go-to-IR type interning, struct field projections,
// and interface implementor sets for one lowered suite.
type typeTable struct {
	pkg              *frontend.TypedPackage
	list             []ir.Type
	labels           map[ir.TypeID]string
	goTypes          map[ir.TypeID]types.Type
	typeIDs          map[ir.Type]ir.TypeID // structural keys contain only scalar fields
	basicIDs         map[types.BasicKind]ir.TypeID
	distinctBasicIDs bool
	named            map[*types.Named]ir.TypeID
	structs          map[*types.Struct]ir.TypeID
	interfaces       map[types.Type]ir.TypeID
	fields           fieldUses
	methods          methodUses
	worlds           worldCache
	opaque           opaqueErrors
}

func newTypeTable(pkg *frontend.TypedPackage, selection Selection) typeTable {
	worlds := selection.worlds
	worlds.inferred = maps.Clone(selection.worlds.inferred)
	return typeTable{
		pkg:              pkg,
		labels:           map[ir.TypeID]string{},
		goTypes:          map[ir.TypeID]types.Type{},
		typeIDs:          map[ir.Type]ir.TypeID{},
		basicIDs:         map[types.BasicKind]ir.TypeID{},
		distinctBasicIDs: selection.usesInterfaces || len(selection.worlds.explicit) > 0,
		named:            map[*types.Named]ir.TypeID{},
		structs:          map[*types.Struct]ir.TypeID{},
		interfaces:       map[types.Type]ir.TypeID{},
		fields:           maps.Clone(selection.fields),
		methods:          selection.methods,
		worlds:           worlds,
		opaque:           selection.opaque,
	}
}

func (tt *typeTable) pos(n ast.Node) token.Position    { return tt.posOf(n.Pos()) }
func (tt *typeTable) posOf(p token.Pos) token.Position { return tt.pkg.Fset.PositionFor(p, false) }
func (tt *typeTable) at(id ir.TypeID) ir.Type          { return tt.list[id] }
func (tt *typeTable) goType(id ir.TypeID) types.Type   { return tt.goTypes[id] }
func (tt *typeTable) boolType() ir.TypeID              { return tt.intern(ir.BoolType{}) }
func (tt *typeTable) int64Type() ir.TypeID             { return tt.intern(ir.IntType{Bits: 64, Signed: true}) }
func (tt *typeTable) uint64Type() ir.TypeID            { return tt.intern(ir.IntType{Bits: 64}) }
func (tt *typeTable) stringType() ir.TypeID            { return tt.intern(ir.StringType{}) }

func (tt *typeTable) base(id ir.TypeID) ir.Type {
	for {
		named, ok := tt.list[id].(ir.NamedType)
		if !ok {
			return tt.list[id]
		}
		id = named.Underlying
	}
}

func (tt *typeTable) pointerElem(id ir.TypeID) (ir.TypeID, bool) {
	ptr, ok := tt.list[id].(ir.PointerType)
	return ptr.Elem, ok
}

func (tt *typeTable) addMethod(id ir.TypeID, fn ir.FuncID) bool {
	named, ok := tt.list[id].(ir.NamedType)
	if !ok {
		return false
	}
	named.Methods = append(named.Methods, fn)
	tt.list[id] = named
	return true
}

func (tt *typeTable) fieldIndex(st *types.Struct, index int) int {
	return tt.fields.projection(st)[index]
}

func (tt *typeTable) intern(t ir.Type) ir.TypeID {
	if id, ok := tt.typeIDs[t]; ok {
		return id
	}
	id := ir.TypeID(len(tt.list))
	tt.list = append(tt.list, t)
	tt.typeIDs[t] = id
	return id
}

func (tt *typeTable) lower(t types.Type) (ir.TypeID, error) {
	t = types.Unalias(types.Default(t))
	id, err := tt.typeID(t)
	if err == nil {
		tt.goTypes[id] = t
	}
	return id, err
}

func (tt *typeTable) typeID(t types.Type) (ir.TypeID, error) {
	switch t := t.(type) {
	case *types.Named:
		if _, cached := tt.named[t]; !cached && t.TypeArgs().Len() > 0 {
			if other, ok := identicalKey(tt.named, t); ok {
				t = other
			}
		}
		if id, ok := tt.named[t]; ok {
			if id < 0 {
				id = ir.TypeID(len(tt.list))
				tt.list = append(tt.list, nil)
				tt.named[t] = id
			}
			return id, nil
		}
		tt.named[t] = -1
		base, err := tt.namedBase(t)
		if err != nil {
			delete(tt.named, t)
			return 0, err
		}
		named := ir.NamedType{Name: t.Obj().Name(), Underlying: base}
		id := tt.named[t]
		if id < 0 {
			id = ir.TypeID(len(tt.list))
			tt.list = append(tt.list, named)
			tt.named[t] = id
		} else {
			tt.list[id] = named
		}
		return id, nil
	case *types.Interface:
		return tt.lowerInterface(t, t)
	case *types.Struct:
		if other, ok := identicalKey(tt.structs, t); ok {
			return tt.structs[other], nil
		}
		projection := tt.fields.projection(t)
		fields := []ir.Field{}
		for i := range t.NumFields() {
			if projection[i] < 0 {
				continue
			}
			f := t.Field(i)
			id, err := tt.lower(f.Type())
			if err != nil {
				return 0, fmt.Errorf("%s: struct field %s: %w", tt.posOf(f.Pos()), f.Name(), err)
			}
			fields = append(fields, ir.Field{Name: f.Name(), Type: id})
		}
		id := ir.TypeID(len(tt.list))
		tt.list = append(tt.list, ir.StructType{Fields: fields})
		tt.structs[t] = id
		return id, nil
	case *types.Array:
		if _, ok := t.Elem().Underlying().(*types.Basic); !ok {
			return 0, fmt.Errorf("unsupported array element type %s", t.Elem())
		}
		elem, err := tt.lower(t.Elem())
		if err != nil {
			return 0, err
		}
		return tt.intern(ir.ArrayType{Len: t.Len(), Elem: elem}), nil
	case *types.Slice:
		if _, ok := t.Elem().Underlying().(*types.Basic); !ok {
			return 0, fmt.Errorf("unsupported slice element type %s", t.Elem())
		}
		elem, err := tt.lower(t.Elem())
		if err != nil {
			return 0, err
		}
		return tt.intern(ir.SliceType{Elem: elem}), nil
	case *types.Pointer:
		elem, err := tt.lower(t.Elem())
		if err != nil {
			return 0, err
		}
		return tt.intern(ir.PointerType{Elem: elem, ZeroSize: amd64Sizes.Sizeof(t.Elem()) == 0}), nil
	case *types.Basic:
		if t.Info()&types.IsString != 0 {
			return tt.stringType(), nil
		}
		if t.Kind() == types.Bool {
			return tt.boolType(), nil
		}
		if t.Info()&types.IsInteger != 0 {
			bits := int(amd64Sizes.Sizeof(t)) * 8
			integer := ir.IntType{Bits: bits, Signed: t.Info()&types.IsUnsigned == 0}
			// Go distinguishes these from machine words even on 64-bit targets.
			if tt.distinctBasicIDs && (t.Kind() == types.Int64 || t.Kind() == types.Uint64 || t.Kind() == types.Uintptr) {
				if id, ok := tt.basicIDs[t.Kind()]; ok {
					return id, nil
				}
				id := ir.TypeID(len(tt.list))
				tt.list = append(tt.list, integer)
				tt.basicIDs[t.Kind()] = id
				return id, nil
			}
			return tt.intern(integer), nil
		}
	}
	return 0, fmt.Errorf("unsupported Go type %s", t)
}

// namedBase decides which named types may fall back to an opaque representation.
func (tt *typeTable) namedBase(t *types.Named) (ir.TypeID, error) {
	imported := t.Obj().Pkg() != nil && t.Obj().Pkg() != tt.pkg.Pkg
	switch u := t.Underlying().(type) {
	case *types.Interface:
		return tt.lowerInterface(t, u)
	case *types.Signature:
		return tt.intern(ir.ExternalType{Name: "func"}), nil
	case *types.Basic, *types.Struct, *types.Array:
		// Opaque equality would be unsound for values containing NaN.
		return tt.lower(u)
	case *types.Slice:
		if id, err := tt.lower(u); err == nil || !imported {
			return id, err
		}
	case *types.Map, *types.Chan:
		// These only have an opaque representation.
	default:
		if imported {
			return tt.lower(u)
		}
	}
	if !imported {
		return 0, fmt.Errorf("unsupported named type %s", t)
	}
	return tt.intern(ir.ExternalType{Name: t.String()}), nil
}

func identicalKey[T interface {
	types.Type
	comparable
}, V any](table map[T]V, t T) (T, bool) {
	if _, ok := table[t]; ok {
		return t, true
	}
	for other := range table {
		if types.Identical(other, t) {
			return other, true
		}
	}
	return t, false
}

// backingArray lowers the pointer to a slice's backing array of n elements and the array itself.
func (tt *typeTable) backingArray(slice types.Type, n int64) (ptrTy, arrTy ir.TypeID, err error) {
	arr := types.NewArray(slice.Underlying().(*types.Slice).Elem(), n)
	if ptrTy, err = tt.lower(types.NewPointer(arr)); err != nil {
		return 0, 0, err
	}
	return ptrTy, tt.base(ptrTy).(ir.PointerType).Elem, nil
}
