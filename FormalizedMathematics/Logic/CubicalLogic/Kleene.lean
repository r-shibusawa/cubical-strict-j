/-!
# Terms over the three-element Kleene algebra

The three-element Kleene algebra has the elements `zero < half < one`, with the lattice
operations of a chain and the reversal which exchanges `zero` and `one` and fixes `half`.
The relation `Below x y` holds if `x = half` or `x = y`. All operations are monotone for this
relation (`eval_mono`). Consequently a term in one variable with the values `zero` at `zero` and
`one` at `one` has the value `half` at `half` (`eval_half`).
-/

namespace CubicalLogic.Kleene

/-- The three-element Kleene algebra. -/
inductive K3 where
  | zero | half | one
  deriving DecidableEq

open K3

def join : K3 → K3 → K3
  | zero, zero => zero
  | zero, half => half
  | zero, one => one
  | half, zero => half
  | half, half => half
  | half, one => one
  | one, zero => one
  | one, half => one
  | one, one => one

def meet : K3 → K3 → K3
  | zero, zero => zero
  | zero, half => zero
  | zero, one => zero
  | half, zero => zero
  | half, half => half
  | half, one => half
  | one, zero => zero
  | one, half => half
  | one, one => one

def rev : K3 → K3
  | zero => one
  | half => half
  | one => zero

/-- `x` is `half` or equal to `y`. -/
def Below (x y : K3) : Prop := x = half ∨ x = y

theorem below_refl (x : K3) : Below x x := Or.inr rfl

theorem join_mono {x x' y y' : K3} (hx : Below x x') (hy : Below y y') :
    Below (join x y) (join x' y') := by
  cases x <;> cases x' <;> cases y <;> cases y' <;>
    first
      | exact Or.inl rfl
      | exact Or.inr rfl
      | (cases hx with | inl h => cases h | inr h => cases h)
      | (cases hy with | inl h => cases h | inr h => cases h)

theorem meet_mono {x x' y y' : K3} (hx : Below x x') (hy : Below y y') :
    Below (meet x y) (meet x' y') := by
  cases x <;> cases x' <;> cases y <;> cases y' <;>
    first
      | exact Or.inl rfl
      | exact Or.inr rfl
      | (cases hx with | inl h => cases h | inr h => cases h)
      | (cases hy with | inl h => cases h | inr h => cases h)

theorem rev_mono {x x' : K3} (hx : Below x x') : Below (rev x) (rev x') := by
  cases x <;> cases x' <;>
    first
      | exact Or.inl rfl
      | exact Or.inr rfl
      | (cases hx with | inl h => cases h | inr h => cases h)

/-- Terms in variables indexed by natural numbers. -/
inductive Term where
  | var : Nat → Term
  | zero : Term
  | one : Term
  | join : Term → Term → Term
  | meet : Term → Term → Term
  | rev : Term → Term

def eval (v : Nat → K3) : Term → K3
  | Term.var n => v n
  | Term.zero => K3.zero
  | Term.one => K3.one
  | Term.join s t => join (eval v s) (eval v t)
  | Term.meet s t => meet (eval v s) (eval v t)
  | Term.rev t => rev (eval v t)

/-- Term functions are monotone for `Below`. -/
theorem eval_mono {v w : Nat → K3} (h : ∀ n, Below (v n) (w n)) :
    ∀ t : Term, Below (eval v t) (eval w t)
  | Term.var n => h n
  | Term.zero => below_refl _
  | Term.one => below_refl _
  | Term.join s t => join_mono (eval_mono h s) (eval_mono h t)
  | Term.meet s t => meet_mono (eval_mono h s) (eval_mono h t)
  | Term.rev t => rev_mono (eval_mono h t)

/-- A term which is `zero` at the constant assignment `zero` and `one` at the constant
assignment `one` is `half` at the constant assignment `half`. -/
theorem eval_half (t : Term) (h0 : eval (fun _ => zero) t = zero)
    (h1 : eval (fun _ => one) t = one) : eval (fun _ => half) t = half := by
  have a := eval_mono (v := fun _ => half) (w := fun _ => zero) (fun _ => Or.inl rfl) t
  have b := eval_mono (v := fun _ => half) (w := fun _ => one) (fun _ => Or.inl rfl) t
  rw [h0] at a
  rw [h1] at b
  cases a with
  | inl h => exact h
  | inr h =>
    cases b with
    | inl h' => exact h'
    | inr h' => rw [h] at h'; cases h'

end CubicalLogic.Kleene
