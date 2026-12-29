import FormalizedMathematics.Logic.CubicalLogic.Kleene

/-!
# Substitution in terms over the three-element Kleene algebra

A substitution `a : Nat → Term` acts on terms (`subst`), and the value of `subst a t` at an
assignment `v` is the value of `t` at the assignment `n ↦ eval v (a n)` (`eval_subst`).
The assignment `n ↦ eval v (a n)` is Boolean if `v` is Boolean (`eval_boolean`, `push_boolean`),
and it is monotone in `v` for the relation `Below` (`push_mono`).

Consequently a step of a walk is transported along a substitution (`step_transport`): if two
Boolean assignments `q`, `q'` and an assignment `p` below both have prescribed values under the
pair `(subst a s, subst a t)`, then the assignments obtained by composing with `a` are again two
Boolean assignments and an assignment below both, with the same values under the pair `(s, t)`.
-/

namespace CubicalLogic.Kleene

open K3

/-- An element is Boolean if it is not `half`. -/
def Boolean (x : K3) : Prop := x ≠ half

theorem join_boolean {x y : K3} (hx : Boolean x) (hy : Boolean y) : Boolean (join x y) := by
  cases x <;> cases y <;> first
    | exact fun h => K3.noConfusion h
    | exact absurd rfl hx
    | exact absurd rfl hy

theorem meet_boolean {x y : K3} (hx : Boolean x) (hy : Boolean y) : Boolean (meet x y) := by
  cases x <;> cases y <;> first
    | exact fun h => K3.noConfusion h
    | exact absurd rfl hx
    | exact absurd rfl hy

theorem rev_boolean {x : K3} (hx : Boolean x) : Boolean (rev x) := by
  cases x <;> first
    | exact fun h => K3.noConfusion h
    | exact absurd rfl hx

/-- Term functions map Boolean assignments to Boolean values. -/
theorem eval_boolean {v : Nat → K3} (h : ∀ n, Boolean (v n)) : ∀ t : Term, Boolean (eval v t)
  | Term.var n => h n
  | Term.zero => fun e => K3.noConfusion e
  | Term.one => fun e => K3.noConfusion e
  | Term.join s t => join_boolean (eval_boolean h s) (eval_boolean h t)
  | Term.meet s t => meet_boolean (eval_boolean h s) (eval_boolean h t)
  | Term.rev t => rev_boolean (eval_boolean h t)

/-- Substitution of terms for the variables. -/
def subst (a : Nat → Term) : Term → Term
  | Term.var n => a n
  | Term.zero => Term.zero
  | Term.one => Term.one
  | Term.join s t => Term.join (subst a s) (subst a t)
  | Term.meet s t => Term.meet (subst a s) (subst a t)
  | Term.rev t => Term.rev (subst a t)

/-- The assignment obtained from `v` by composing with the substitution `a`. -/
def push (a : Nat → Term) (v : Nat → K3) : Nat → K3 := fun n => eval v (a n)

theorem eval_subst (a : Nat → Term) (v : Nat → K3) :
    ∀ t : Term, eval v (subst a t) = eval (push a v) t
  | Term.var _ => rfl
  | Term.zero => rfl
  | Term.one => rfl
  | Term.join s t => by
      show join (eval v (subst a s)) (eval v (subst a t)) = join (eval (push a v) s) (eval (push a v) t)
      rw [eval_subst a v s, eval_subst a v t]
  | Term.meet s t => by
      show meet (eval v (subst a s)) (eval v (subst a t)) = meet (eval (push a v) s) (eval (push a v) t)
      rw [eval_subst a v s, eval_subst a v t]
  | Term.rev t => by
      show rev (eval v (subst a t)) = rev (eval (push a v) t)
      rw [eval_subst a v t]

theorem push_boolean (a : Nat → Term) {v : Nat → K3} (h : ∀ n, Boolean (v n)) :
    ∀ n, Boolean (push a v n) := fun n => eval_boolean h (a n)

theorem push_mono (a : Nat → Term) {v w : Nat → K3} (h : ∀ n, Below (v n) (w n)) :
    ∀ n, Below (push a v n) (push a w n) := fun n => eval_mono h (a n)

/-- A step of a walk in the pair `(subst a s, subst a t)` gives a step of a walk in `(s, t)`
with the same values. -/
theorem step_transport (a : Nat → Term) (s t : Term) {q q' p : Nat → K3} {x y x' y' ex ey : K3}
    (hq : ∀ n, Boolean (q n)) (hq' : ∀ n, Boolean (q' n))
    (hp : ∀ n, Below (p n) (q n)) (hp' : ∀ n, Below (p n) (q' n))
    (h1 : eval q (subst a s) = x ∧ eval q (subst a t) = y)
    (h2 : eval q' (subst a s) = x' ∧ eval q' (subst a t) = y')
    (h3 : eval p (subst a s) = ex ∧ eval p (subst a t) = ey) :
    (∀ n, Boolean (push a q n)) ∧ (∀ n, Boolean (push a q' n)) ∧
    (∀ n, Below (push a p n) (push a q n)) ∧ (∀ n, Below (push a p n) (push a q' n)) ∧
    (eval (push a q) s = x ∧ eval (push a q) t = y) ∧
    (eval (push a q') s = x' ∧ eval (push a q') t = y') ∧
    (eval (push a p) s = ex ∧ eval (push a p) t = ey) := by
  refine ⟨push_boolean a hq, push_boolean a hq', push_mono a hp, push_mono a hp', ?_, ?_, ?_⟩
  · rw [← eval_subst a q s, ← eval_subst a q t]; exact h1
  · rw [← eval_subst a q' s, ← eval_subst a q' t]; exact h2
  · rw [← eval_subst a p s, ← eval_subst a p t]; exact h3

end CubicalLogic.Kleene
