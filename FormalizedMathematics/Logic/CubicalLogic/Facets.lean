/-!
# Colourings of a cube whose facets see at most two colours

A point is a sequence of truth values; only three coordinates are used. A colouring assigns a
colour to every point. The facet `(i, b)` consists of the points whose `i`-th coordinate is
`b`. It *sees at most two colours* if among any three of its points two have the same colour
(`AtMostTwo`). If all six facets in three different directions see at most two colours, then
there are no four points with four different colours (`no_four_colours`).

The proof is by the following steps. If two of four points with different colours agree in two
directions, a point of the opposite facet in the first direction gives a contradiction
(`agree_twice`). Otherwise the points which agree with one of the four points in two
directions all have its colour (`quadrant`), and moving three of the points into one facet of
the third direction gives three colours there.
-/

namespace CubicalLogic.Facets

variable {α : Type}

/-- The point `p` with the `i`-th coordinate replaced by `b`. -/
def setc (p : Nat → Bool) (i : Nat) (b : Bool) : Nat → Bool := fun n => if n = i then b else p n

theorem setc_same (p : Nat → Bool) (i : Nat) (b : Bool) : setc p i b i = b :=
  if_pos rfl

theorem setc_other (p : Nat → Bool) {i j : Nat} (b : Bool) (h : j ≠ i) : setc p i b j = p j :=
  if_neg h

/-- Among any three points of the facet `(i, b)` two have the same colour. -/
def AtMostTwo (c : (Nat → Bool) → α) (i : Nat) (b : Bool) : Prop :=
  ∀ p q r : Nat → Bool, p i = b → q i = b → r i = b → c p = c q ∨ c p = c r ∨ c q = c r

theorem eq_not_of_ne {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b
  · exact (h rfl).elim
  · rfl
  · rfl
  · exact (h rfl).elim

/-- Four points with different colours. -/
structure Four (c : (Nat → Bool) → α) (P Q R S : Nat → Bool) : Prop where
  pq : c P ≠ c Q
  pr : c P ≠ c R
  ps : c P ≠ c S
  qr : c Q ≠ c R
  qs : c Q ≠ c S
  rs : c R ≠ c S

variable {c : (Nat → Bool) → α} {P Q R S : Nat → Bool}

theorem Four.swapRS (h : Four c P Q R S) : Four c P Q S R :=
  ⟨h.pq, h.ps, h.pr, h.qs, h.qr, fun e => h.rs e.symm⟩

theorem Four.swapQR (h : Four c P Q R S) : Four c P R Q S :=
  ⟨h.pr, h.pq, h.ps, fun e => h.qr e.symm, h.rs, h.qs⟩

theorem Four.swapPQ (h : Four c P Q R S) : Four c Q P R S :=
  ⟨fun e => h.pq e.symm, h.qr, h.qs, h.pr, h.ps, h.rs⟩

/-- One of the other three points agrees with `P` in the direction `i`. -/
theorem agree (h : Four c P Q R S) {i : Nat} (hi : ∀ b, AtMostTwo c i b) :
    Q i = P i ∨ R i = P i ∨ S i = P i := by
  by_cases hq : Q i = P i
  · exact Or.inl hq
  by_cases hr : R i = P i
  · exact Or.inr (Or.inl hr)
  by_cases hs : S i = P i
  · exact Or.inr (Or.inr hs)
  exfalso
  rcases hi (!P i) Q R S (eq_not_of_ne hq) (eq_not_of_ne hr) (eq_not_of_ne hs) with e | e | e
  · exact h.qr e
  · exact h.qs e
  · exact h.rs e

/-- Two of the four points cannot agree in two directions. -/
theorem agree_twice (h : Four c P Q R S) {i j : Nat} (hij : i ≠ j)
    (hi : ∀ b, AtMostTwo c i b) (hj : ∀ b, AtMostTwo c j b)
    (qi : Q i = P i) (qj : Q j = P j) : False := by
  have ri : R i ≠ P i := fun e => by
    rcases hi (P i) P Q R rfl qi e with e | e | e
    · exact h.pq e
    · exact h.pr e
    · exact h.qr e
  have si : S i ≠ P i := fun e => by
    rcases hi (P i) P Q S rfl qi e with e | e | e
    · exact h.pq e
    · exact h.ps e
    · exact h.qs e
  let T := setc P i (!P i)
  have ti : T i = !P i := setc_same P i _
  have tj : T j = P j := setc_other P _ (fun e => hij e.symm)
  rcases hi (!P i) R S T (eq_not_of_ne ri) (eq_not_of_ne si) ti with e | e | e
  · exact h.rs e
  · rcases hj (P j) P Q T rfl qj tj with e' | e' | e'
    · exact h.pq e'
    · exact h.pr (e'.trans e.symm)
    · exact h.qr (e'.trans e.symm)
  · rcases hj (P j) P Q T rfl qj tj with e' | e' | e'
    · exact h.pq e'
    · exact h.ps (e'.trans e.symm)
    · exact h.qs (e'.trans e.symm)

/-- If `Q` agrees with `P` in the direction `i` and `R` agrees with `P` in the direction `j`,
then every point which agrees with `P` in both directions has the colour of `P`. -/
theorem pure (h : Four c P Q R S) {i j : Nat}
    (hi : ∀ b, AtMostTwo c i b) (hj : ∀ b, AtMostTwo c j b)
    (qi : Q i = P i) (rj : R j = P j) (T : Nat → Bool) (ti : T i = P i) (tj : T j = P j) :
    c T = c P := by
  rcases hi (P i) P Q T rfl qi ti with e | e | e
  · exact absurd e h.pq
  · exact e.symm
  · rcases hj (P j) P R T rfl rj tj with e' | e' | e'
    · exact absurd e' h.pr
    · exact e'.symm
    · exact absurd (e.trans e'.symm) h.qr

/-- The points which agree with `P` in two directions have the colour of `P`. -/
theorem quadrant (h : Four c P Q R S) {i j : Nat} (hij : i ≠ j)
    (hi : ∀ b, AtMostTwo c i b) (hj : ∀ b, AtMostTwo c j b)
    (T : Nat → Bool) (ti : T i = P i) (tj : T j = P j) : c T = c P := by
  rcases agree h hi with qi | ri | si
  · rcases agree h hj with qj | rj | sj
    · exact (agree_twice h hij hi hj qi qj).elim
    · exact pure h hi hj qi rj T ti tj
    · exact pure h.swapRS hi hj qi sj T ti tj
  · rcases agree h hj with qj | rj | sj
    · exact pure h.swapQR hi hj ri qj T ti tj
    · exact (agree_twice h.swapQR hij hi hj ri rj).elim
    · exact pure h.swapQR.swapRS hi hj ri sj T ti tj
  · rcases agree h hj with qj | rj | sj
    · exact pure h.swapRS.swapQR hi hj si qj T ti tj
    · exact pure h.swapRS.swapQR.swapRS hi hj si rj T ti tj
    · exact (agree_twice h.swapRS.swapQR hij hi hj si sj).elim

/-- If the facets in three directions see at most two colours each, no four points have four
different colours. -/
theorem no_four_colours (h : Four c P Q R S) {i j k : Nat}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : ∀ b, AtMostTwo c i b) (hj : ∀ b, AtMostTwo c j b) (hk : ∀ b, AtMostTwo c k b) :
    False := by
  have move : ∀ X : Nat → Bool, setc X k false i = X i ∧ setc X k false j = X j := fun X =>
    ⟨setc_other X _ hik, setc_other X _ hjk⟩
  have eP : c (setc P k false) = c P := quadrant h hij hi hj _ (move P).1 (move P).2
  have eQ : c (setc Q k false) = c Q := quadrant h.swapPQ hij hi hj _ (move Q).1 (move Q).2
  have eR : c (setc R k false) = c R :=
    quadrant h.swapQR.swapPQ hij hi hj _ (move R).1 (move R).2
  rcases hk false _ _ _ (setc_same P k false) (setc_same Q k false) (setc_same R k false)
    with e | e | e
  · exact h.pq (eP.symm.trans (e.trans eQ))
  · exact h.pr (eP.symm.trans (e.trans eR))
  · exact h.qr (eQ.symm.trans (e.trans eR))

end CubicalLogic.Facets
