/-!
# Terms over the four-element de Morgan algebra

The four-element de Morgan algebra is the set of pairs of truth values with the lattice
operations in each coordinate and the negation `(a, b) ↦ (¬b, ¬a)`. The relation `Kle x y`
holds if the first coordinate does not decrease and the second does not increase. All operations
are monotone for this relation (`eval_mono`), and they commute with the exchange of the two
coordinates (`eval_swap`).

A clause is given by two sets of variables, `pos` and `neg`: the variables which occur in it and
the variables whose negations occur in it. Its point `clausePoint pos neg` has the first
coordinate `pos n` and the second coordinate `¬ neg n` at the variable `n`. The theorems
`clause_below_fst` and `clause_below_snd` say: if a term has the first coordinate `true` at this
point, then it has the first (second) coordinate `true` at every point at which all literals of
the clause have the first (second) coordinate `true`. So the clause is below the term in the
order of term functions. Together with `join_prime` this shows that a clause which is below a
join of two terms is below one of them.
-/

namespace CubicalLogic.DeMorgan

/-- The four-element de Morgan algebra. -/
abbrev D := Bool × Bool

def join (x y : D) : D := (x.1 || y.1, x.2 || y.2)
def meet (x y : D) : D := (x.1 && y.1, x.2 && y.2)
def neg (x : D) : D := (!x.2, !x.1)
def swap (x : D) : D := (x.2, x.1)

/-- The first coordinate does not decrease and the second does not increase. -/
def Kle (x y : D) : Prop := (x.1 = true → y.1 = true) ∧ (y.2 = true → x.2 = true)

/-- Terms in variables indexed by natural numbers. -/
inductive Term where
  | var : Nat → Term
  | zero : Term
  | one : Term
  | join : Term → Term → Term
  | meet : Term → Term → Term
  | neg : Term → Term

def eval (v : Nat → D) : Term → D
  | Term.var n => v n
  | Term.zero => (false, false)
  | Term.one => (true, true)
  | Term.join s t => join (eval v s) (eval v t)
  | Term.meet s t => meet (eval v s) (eval v t)
  | Term.neg t => neg (eval v t)

theorem join_mono {x x' y y' : D} (hx : Kle x x') (hy : Kle y y') :
    Kle (join x y) (join x' y') := by
  obtain ⟨a, b⟩ := x; obtain ⟨a', b'⟩ := x'; obtain ⟨c, d⟩ := y; obtain ⟨c', d'⟩ := y'
  obtain ⟨h1, h2⟩ := hx; obtain ⟨h3, h4⟩ := hy
  cases a <;> cases a' <;> cases b <;> cases b' <;> cases c <;> cases c' <;> cases d <;>
    cases d' <;> refine ⟨fun h => ?_, fun h => ?_⟩ <;>
    first
      | rfl
      | (exact Bool.noConfusion (show false = true from h))
      | (exact Bool.noConfusion (show false = true from h1 rfl))
      | (exact Bool.noConfusion (show false = true from h2 rfl))
      | (exact Bool.noConfusion (show false = true from h3 rfl))
      | (exact Bool.noConfusion (show false = true from h4 rfl))

theorem meet_mono {x x' y y' : D} (hx : Kle x x') (hy : Kle y y') :
    Kle (meet x y) (meet x' y') := by
  obtain ⟨a, b⟩ := x; obtain ⟨a', b'⟩ := x'; obtain ⟨c, d⟩ := y; obtain ⟨c', d'⟩ := y'
  obtain ⟨h1, h2⟩ := hx; obtain ⟨h3, h4⟩ := hy
  cases a <;> cases a' <;> cases b <;> cases b' <;> cases c <;> cases c' <;> cases d <;>
    cases d' <;> refine ⟨fun h => ?_, fun h => ?_⟩ <;>
    first
      | rfl
      | (exact Bool.noConfusion (show false = true from h))
      | (exact Bool.noConfusion (show false = true from h1 rfl))
      | (exact Bool.noConfusion (show false = true from h2 rfl))
      | (exact Bool.noConfusion (show false = true from h3 rfl))
      | (exact Bool.noConfusion (show false = true from h4 rfl))

theorem neg_mono {x x' : D} (hx : Kle x x') : Kle (neg x) (neg x') := by
  obtain ⟨a, b⟩ := x; obtain ⟨a', b'⟩ := x'
  obtain ⟨h1, h2⟩ := hx
  cases a <;> cases a' <;> cases b <;> cases b' <;> refine ⟨fun h => ?_, fun h => ?_⟩ <;>
    first
      | rfl
      | (exact Bool.noConfusion (show false = true from h))
      | (exact Bool.noConfusion (show false = true from h1 rfl))
      | (exact Bool.noConfusion (show false = true from h2 rfl))

/-- Term functions are monotone for `Kle`. -/
theorem eval_mono {v w : Nat → D} (h : ∀ n, Kle (v n) (w n)) :
    ∀ t : Term, Kle (eval v t) (eval w t)
  | Term.var n => h n
  | Term.zero => ⟨fun e => e, fun e => e⟩
  | Term.one => ⟨fun e => e, fun e => e⟩
  | Term.join s t => join_mono (eval_mono h s) (eval_mono h t)
  | Term.meet s t => meet_mono (eval_mono h s) (eval_mono h t)
  | Term.neg t => neg_mono (eval_mono h t)

/-- Term functions commute with the exchange of the coordinates. -/
theorem eval_swap (v : Nat → D) :
    ∀ t : Term, eval (fun n => swap (v n)) t = swap (eval v t)
  | Term.var _ => rfl
  | Term.zero => rfl
  | Term.one => rfl
  | Term.join s t => by simp only [eval, eval_swap v s, eval_swap v t]; rfl
  | Term.meet s t => by simp only [eval, eval_swap v s, eval_swap v t]; rfl
  | Term.neg t => by simp only [eval, eval_swap v t]; rfl

/-- At a point whose values have equal coordinates, the value of a term has equal coordinates. -/
theorem eval_boolean {v : Nat → D} (h : ∀ n, (v n).1 = (v n).2) :
    ∀ t : Term, (eval v t).1 = (eval v t).2
  | Term.var n => h n
  | Term.zero => rfl
  | Term.one => rfl
  | Term.join s t => by
    show ((eval v s).1 || (eval v t).1) = ((eval v s).2 || (eval v t).2)
    rw [eval_boolean h s, eval_boolean h t]
  | Term.meet s t => by
    show ((eval v s).1 && (eval v t).1) = ((eval v s).2 && (eval v t).2)
    rw [eval_boolean h s, eval_boolean h t]
  | Term.neg t => by
    show (!(eval v t).2) = (!(eval v t).1)
    rw [eval_boolean h t]

/-- The point of the clause with the variables `pos` and the negated variables `neg`. -/
def clausePoint (pos ng : Nat → Bool) : Nat → D := fun n => (pos n, !ng n)

/-- A variable has the first coordinate `true` at the point of a clause if and only if it
belongs to the clause. -/
theorem var_at_clausePoint (pos ng : Nat → Bool) (n : Nat) :
    (eval (clausePoint pos ng) (Term.var n)).1 = pos n := rfl

/-- A negated variable has the first coordinate `true` at the point of a clause if and only if
it belongs to the clause. -/
theorem negvar_at_clausePoint (pos ng : Nat → Bool) (n : Nat) :
    (eval (clausePoint pos ng) (Term.neg (Term.var n))).1 = ng n := by
  show (!(!ng n)) = ng n
  cases ng n <;> rfl

theorem clause_below_fst (pos ng : Nat → Bool) (t : Term)
    (ht : (eval (clausePoint pos ng) t).1 = true) (v : Nat → D)
    (hp : ∀ n, pos n = true → (v n).1 = true) (hn : ∀ n, ng n = true → (v n).2 = false) :
    (eval v t).1 = true := by
  have h : ∀ n, Kle (clausePoint pos ng n) (v n) := by
    intro n
    refine ⟨hp n, ?_⟩
    intro h2
    show (!ng n) = true
    cases hng : ng n with
    | false => rfl
    | true => have := hn n hng; rw [this] at h2; cases h2
  exact (eval_mono h t).1 ht

theorem clause_below_snd (pos ng : Nat → Bool) (t : Term)
    (ht : (eval (clausePoint pos ng) t).1 = true) (v : Nat → D)
    (hp : ∀ n, pos n = true → (v n).2 = true) (hn : ∀ n, ng n = true → (v n).1 = false) :
    (eval v t).2 = true := by
  have h := clause_below_fst pos ng t ht (fun n => swap (v n)) hp hn
  rw [eval_swap] at h
  exact h

/-- A clause which is below a join is below one of the two terms. -/
theorem join_prime (pos ng : Nat → Bool) (s t : Term)
    (h : (eval (clausePoint pos ng) (Term.join s t)).1 = true) :
    (eval (clausePoint pos ng) s).1 = true ∨ (eval (clausePoint pos ng) t).1 = true := by
  have h' : ((eval (clausePoint pos ng) s).1 || (eval (clausePoint pos ng) t).1) = true := h
  cases hs : (eval (clausePoint pos ng) s).1 with
  | true => exact Or.inl rfl
  | false => rw [hs] at h'; exact Or.inr h'

end CubicalLogic.DeMorgan
