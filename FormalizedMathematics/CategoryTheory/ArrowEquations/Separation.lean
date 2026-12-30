/-!
# Separating two labelled trees by a strategy

Trees have blank nodes, leaves with a label, and inner nodes with a label and a list of subtrees.
A strategy assigns to a state and an inner label the index of a subtree and a new state; the
outcome of a tree in a state (`out`) is obtained by following the strategy from the root: it is
`none` at a blank node, or at an index without a subtree, and the label of the leaf with the
last state at a leaf.

The states used here are pairs `(d, b)` of a depth and a flag. A table `s` gives, for a depth,
a flag and an inner label, an index and a flag; the strategy `lift s` increases the depth by one
in each step and keeps the flag `true` once it is set.

Main statement (`separation`): let the number of subtrees of an inner node be determined by its
label (`wf`), and let every subtree which is not a blank node contain a leaf (`adm`). Then for
two different trees there is a strategy whose outcomes from the state `(0, false)` are different.
-/

namespace ArrowEquations

/-- Trees with blank nodes, labelled leaves and labelled inner nodes. -/
inductive Tree where
  | blank : Tree
  | leaf (x : Nat) : Tree
  | node (g : Nat) (cs : List Tree) : Tree

mutual
/-- The outcome of a tree in a state, for a strategy `σ` with states in `Q`. -/
def out {Q : Type} (σ : Q → Nat → Nat × Q) : Tree → Q → Option (Nat × Q)
  | .blank, _ => none
  | .leaf x, q => some (x, q)
  | .node g cs, q => outL σ cs (σ q g).1 (σ q g).2
/-- The outcome of the subtree with a given index in a list of subtrees. -/
def outL {Q : Type} (σ : Q → Nat → Nat × Q) : List Tree → Nat → Q → Option (Nat × Q)
  | [], _, _ => none
  | t :: _, 0, q => out σ t q
  | _ :: ts, i + 1, q => outL σ ts i q
end

mutual
/-- The tree contains a leaf. -/
def hasLeaf : Tree → Bool
  | .blank => false
  | .leaf _ => true
  | .node _ cs => anyLeaf cs
/-- One of the trees of the list contains a leaf. -/
def anyLeaf : List Tree → Bool
  | [] => false
  | t :: ts => hasLeaf t || anyLeaf ts
end

mutual
/-- Every subtree which is not a blank node contains a leaf. -/
def adm : Tree → Prop
  | .blank => True
  | .leaf _ => True
  | .node _ cs => anyLeaf cs = true ∧ admL cs
/-- All trees of the list satisfy `adm`. -/
def admL : List Tree → Prop
  | [] => True
  | t :: ts => adm t ∧ admL ts
end

mutual
/-- The number of subtrees of every inner node with the label `g` is `ar g`. -/
def wf (ar : Nat → Nat) : Tree → Prop
  | .blank => True
  | .leaf _ => True
  | .node g cs => cs.length = ar g ∧ wfL ar cs
/-- All trees of the list satisfy `wf`. -/
def wfL (ar : Nat → Nat) : List Tree → Prop
  | [] => True
  | t :: ts => wf ar t ∧ wfL ar ts
end

/-- States: a depth and a flag. -/
abbrev St := Nat × Bool

/-- A table: for a depth, a flag and an inner label, an index and a flag. -/
abbrev Table := Nat → Bool → Nat → Nat × Bool

/-- The strategy of a table: the depth increases by one, and the flag stays `true`. -/
def lift (s : Table) : St → Nat → Nat × St :=
  fun q g => ((s q.1 q.2 g).1, (q.1 + 1, q.2 || (s q.1 q.2 g).2))

/-- The table which always chooses the index `0` and sets the flag. -/
def dflt : Table := fun _ _ _ => (0, true)

/-- The table `s` with a new value at the depth `d0`, the flag `false` and the label `g0`. -/
def upd (s : Table) (d0 g0 : Nat) (v : Nat × Bool) : Table :=
  fun d b g => if d = d0 then (if b = false then (if g = g0 then v else s d b g) else s d b g)
    else s d b g

theorem upd_same (s : Table) (d0 g0 : Nat) (v : Nat × Bool) : upd s d0 g0 v d0 false g0 = v := by
  show (if d0 = d0 then (if false = false then (if g0 = g0 then v else s d0 false g0)
    else s d0 false g0) else s d0 false g0) = v
  rw [if_pos rfl, if_pos rfl, if_pos rfl]

theorem upd_other (s : Table) (d0 g0 : Nat) (v : Nat × Bool) {g : Nat} (h : g ≠ g0) :
    upd s d0 g0 v d0 false g = s d0 false g := by
  show (if d0 = d0 then (if false = false then (if g = g0 then v else s d0 false g)
    else s d0 false g) else s d0 false g) = s d0 false g
  rw [if_pos rfl, if_pos rfl, if_neg h]

theorem upd_deeper (s : Table) (d0 g0 : Nat) (v : Nat × Bool) {d : Nat} (h : d0 + 1 ≤ d)
    (b : Bool) (g : Nat) : upd s d0 g0 v d b g = s d b g := by
  show (if d = d0 then (if b = false then (if g = g0 then v else s d b g) else s d b g)
    else s d b g) = s d b g
  rw [if_neg (fun e : d = d0 => Nat.lt_irrefl d0 (e ▸ h))]

theorem out_node (s : Table) (g : Nat) (cs : List Tree) (d : Nat) (b : Bool) :
    out (lift s) (.node g cs) (d, b)
      = outL (lift s) cs (s d b g).1 (d + 1, b || (s d b g).2) := rfl

mutual
/-- The outcome from a state of depth `d` depends only on the table at the depths from `d` on. -/
theorem out_agree (s s' : Table) : (t : Tree) → (d : Nat) → (b : Bool) →
    (∀ e b' g, d ≤ e → s e b' g = s' e b' g) → out (lift s) t (d, b) = out (lift s') t (d, b)
  | .blank, _, _, _ => rfl
  | .leaf _, _, _, _ => rfl
  | .node g cs, d, b, h => by
      rw [out_node, out_node, ← h d b g (Nat.le_refl d)]
      exact outL_agree s s' cs _ (d + 1) _ (fun e b' g' he => h e b' g' (Nat.le_of_succ_le he))
theorem outL_agree (s s' : Table) : (cs : List Tree) → (i d : Nat) → (b : Bool) →
    (∀ e b' g, d ≤ e → s e b' g = s' e b' g) →
    outL (lift s) cs i (d, b) = outL (lift s') cs i (d, b)
  | [], _, _, _, _ => rfl
  | t :: _, 0, d, b, h => out_agree s s' t d b h
  | _ :: ts, i + 1, d, b, h => outL_agree s s' ts i d b h
end

mutual
/-- The depth of the last state is at least the depth of the first one. -/
theorem out_depth (s : Table) : (t : Tree) → (d : Nat) → (b : Bool) → (x e : Nat) → (b' : Bool) →
    out (lift s) t (d, b) = some (x, (e, b')) → d ≤ e
  | .blank, _, _, _, _, _, h => by cases h
  | .leaf _, d, _, _, _, _, h => by
      injection h with h; injection h with _ h; injection h with h _; exact h ▸ Nat.le_refl d
  | .node g cs, d, b, x, e, b', h => by
      rw [out_node] at h
      exact Nat.le_of_succ_le (outL_depth s cs _ (d + 1) _ x e b' h)
theorem outL_depth (s : Table) : (cs : List Tree) → (i d : Nat) → (b : Bool) → (x e : Nat) →
    (b' : Bool) → outL (lift s) cs i (d, b) = some (x, (e, b')) → d ≤ e
  | [], _, _, _, _, _, _, h => by cases h
  | t :: _, 0, d, b, x, e, b', h => out_depth s t d b x e b' h
  | _ :: ts, i + 1, d, b, x, e, b', h => outL_depth s ts i d b x e b' h
end

/-- From an inner node the depth increases. -/
theorem out_node_depth (s : Table) (g : Nat) (cs : List Tree) (d : Nat) (b : Bool) (x e : Nat)
    (b' : Bool) (h : out (lift s) (.node g cs) (d, b) = some (x, (e, b'))) : d + 1 ≤ e := by
  rw [out_node] at h
  exact outL_depth s cs _ (d + 1) _ x e b' h

mutual
/-- From a state with the flag `true` the last state has the flag `true`. -/
theorem out_flag (s : Table) : (t : Tree) → (d : Nat) → (x e : Nat) → (b' : Bool) →
    out (lift s) t (d, true) = some (x, (e, b')) → b' = true
  | .blank, _, _, _, _, h => by cases h
  | .leaf _, _, _, _, _, h => by
      injection h with h; injection h with _ h; injection h with _ h; exact h.symm
  | .node g cs, d, x, e, b', h => by
      rw [out_node] at h
      exact outL_flag s cs _ (d + 1) x e b' h
theorem outL_flag (s : Table) : (cs : List Tree) → (i d : Nat) → (x e : Nat) → (b' : Bool) →
    outL (lift s) cs i (d, true) = some (x, (e, b')) → b' = true
  | [], _, _, _, _, _, h => by cases h
  | t :: _, 0, d, x, e, b', h => out_flag s t d x e b' h
  | _ :: ts, i + 1, d, x, e, b', h => outL_flag s ts i d x e b' h
end

/-- The first step at an inner node, for a table with a new value at this node. -/
theorem out_upd (s : Table) (g : Nat) (cs : List Tree) (d i : Nat) :
    out (lift (upd s d g (i, false))) (.node g cs) (d, false)
      = outL (lift s) cs i (d + 1, false) := by
  rw [out_node, upd_same]
  exact outL_agree _ s cs i (d + 1) false (fun e b' g' he => upd_deeper s d g (i, false) he b' g')

mutual
/-- A tree with a leaf has a table which reaches a leaf with the flag `false`. -/
theorem find : (t : Tree) → hasLeaf t = true → (d : Nat) →
    ∃ (s : Table) (x e : Nat), out (lift s) t (d, false) = some (x, (e, false))
  | .blank, h, _ => by cases h
  | .leaf x, _, d => ⟨dflt, x, d, rfl⟩
  | .node g cs, h, d =>
      match findL cs h (d + 1) with
      | ⟨i, s, x, e, hs⟩ => ⟨upd s d g (i, false), x, e, by rw [out_upd]; exact hs⟩
theorem findL : (cs : List Tree) → anyLeaf cs = true → (d : Nat) →
    ∃ (i : Nat) (s : Table) (x e : Nat), outL (lift s) cs i (d, false) = some (x, (e, false))
  | [], h, _ => by cases h
  | t :: ts, h, d =>
      match ht : hasLeaf t with
      | true => match find t ht d with
          | ⟨s, x, e, hs⟩ => ⟨0, s, x, e, hs⟩
      | false =>
          have h' : anyLeaf ts = true := by
            have h2 : (hasLeaf t || anyLeaf ts) = true := h
            rw [ht] at h2; exact h2
          match findL ts h' d with
          | ⟨i, s, x, e, hs⟩ => ⟨i + 1, s, x, e, hs⟩
end

/-- Two different labels at the same depth: the first node continues with the flag `false`. -/
theorem out_upd_fst (s : Table) (g h : Nat) (cs : List Tree) (d i : Nat) (ne : g ≠ h) :
    out (lift (upd (upd s d g (i, false)) d h (0, true))) (.node g cs) (d, false)
      = outL (lift s) cs i (d + 1, false) := by
  rw [out_node, upd_other _ _ _ _ ne, upd_same]
  exact outL_agree _ s cs i (d + 1) false (fun e b' g' he =>
    (upd_deeper _ d h (0, true) he b' g').trans (upd_deeper s d g (i, false) he b' g'))

/-- Two different labels at the same depth: the second node continues with the flag `true`. -/
theorem out_upd_snd (s : Table) (h : Nat) (cs : List Tree) (d : Nat) :
    out (lift (upd s d h (0, true))) (.node h cs) (d, false)
      = outL (lift (upd s d h (0, true))) cs 0 (d + 1, true) := by
  rw [out_node, upd_same]
  rfl

mutual
/-- Two trees are equal, or a table separates them. -/
theorem sep (ar : Nat → Nat) : (u v : Tree) → wf ar u → wf ar v → adm u → adm v → (d : Nat) →
    u = v ∨ ∃ s : Table, out (lift s) u (d, false) ≠ out (lift s) v (d, false)
  | .blank, .blank, _, _, _, _, _ => Or.inl rfl
  | .blank, .leaf _, _, _, _, _, _ => Or.inr ⟨dflt, fun h => by cases h⟩
  | .blank, .node h cs', _, _, _, av, d =>
      match find (.node h cs') av.1 d with
      | ⟨s, _, _, hs⟩ => Or.inr ⟨s, fun h' => by rw [hs] at h'; cases h'⟩
  | .leaf _, .blank, _, _, _, _, _ => Or.inr ⟨dflt, fun h => by cases h⟩
  | .leaf x, .leaf y, _, _, _, _, _ =>
      match Nat.decEq x y with
      | isTrue e => Or.inl (e ▸ rfl)
      | isFalse ne => Or.inr ⟨dflt, fun h => ne (by
          injection h with h; injection h with h _)⟩
  | .leaf x, .node h cs', _, _, _, _, d =>
      Or.inr ⟨dflt, fun h' =>
        Nat.not_succ_le_self d (out_node_depth dflt h cs' d false x d false h'.symm)⟩
  | .node g cs, .blank, _, _, au, _, d =>
      match find (.node g cs) au.1 d with
      | ⟨s, _, _, hs⟩ => Or.inr ⟨s, fun h' => by rw [hs] at h'; cases h'⟩
  | .node g cs, .leaf y, _, _, _, _, d =>
      Or.inr ⟨dflt, fun h' =>
        Nat.not_succ_le_self d (out_node_depth dflt g cs d false y d false h')⟩
  | .node g cs, .node h cs', wu, wv, au, av, d =>
      match Nat.decEq g h with
      | isTrue e =>
          have hl : cs.length = cs'.length := wu.1.trans (e ▸ wv.1.symm)
          match sepL ar cs cs' hl wu.2 wv.2 au.2 av.2 (d + 1) with
          | Or.inl e' => Or.inl (e ▸ e' ▸ rfl)
          | Or.inr ⟨i, s, hs⟩ =>
              Or.inr ⟨upd s d g (i, false), fun h' => hs (by
                rw [← e, out_upd, out_upd] at h'; exact h')⟩
      | isFalse ne =>
          match findL cs au.1 (d + 1) with
          | ⟨i, s, x, e, hs⟩ =>
              Or.inr ⟨upd (upd s d g (i, false)) d h (0, true), fun h' => by
                rw [out_upd_fst s g h cs d i ne, hs, out_upd_snd] at h'
                have hb := outL_flag _ cs' 0 (d + 1) x e false h'.symm
                cases hb⟩
/-- Two lists of trees of the same length are equal, or a table separates two entries. -/
theorem sepL (ar : Nat → Nat) : (cs cs' : List Tree) → cs.length = cs'.length → wfL ar cs →
    wfL ar cs' → admL cs → admL cs' → (d : Nat) →
    cs = cs' ∨ ∃ (i : Nat) (s : Table),
      outL (lift s) cs i (d, false) ≠ outL (lift s) cs' i (d, false)
  | [], [], _, _, _, _, _, _ => Or.inl rfl
  | [], _ :: _, hl, _, _, _, _, _ => Nat.noConfusion hl
  | _ :: _, [], hl, _, _, _, _, _ => Nat.noConfusion hl
  | t :: ts, t' :: ts', hl, wu, wv, au, av, d =>
      match sep ar t t' wu.1 wv.1 au.1 av.1 d with
      | Or.inr ⟨s, hs⟩ => Or.inr ⟨0, s, hs⟩
      | Or.inl e =>
          match sepL ar ts ts' (Nat.succ.inj hl) wu.2 wv.2 au.2 av.2 d with
          | Or.inl e' => Or.inl (e ▸ e' ▸ rfl)
          | Or.inr ⟨i, s, hs⟩ => Or.inr ⟨i + 1, s, hs⟩
end

/-- **Separation.** Two different trees, in which the label of an inner node determines the
number of its subtrees and every subtree which is not a blank node contains a leaf, have
different outcomes from the state `(0, false)` for some strategy. -/
theorem separation (ar : Nat → Nat) (u v : Tree) (wu : wf ar u) (wv : wf ar v) (au : adm u)
    (av : adm v) (h : u ≠ v) :
    ∃ σ : St → Nat → Nat × St, out σ u (0, false) ≠ out σ v (0, false) :=
  match sep ar u v wu wv au av 0 with
  | Or.inl e => absurd e h
  | Or.inr ⟨s, hs⟩ => ⟨lift s, hs⟩

end ArrowEquations
