module

public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic

public section

open scoped Pointwise

namespace Set
variable {α : Type*}

section Mul
variable [Mul α]

@[to_additive] lemma singleton_mul' (a : α) (s : Set α) : {a} * s = a • s := singleton_mul


end Mul
end Set
