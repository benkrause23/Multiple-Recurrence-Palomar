module

public import MultipleRecurrence.Paper.OneIncChainTree

/-! # Lemma 4.1, Step 2: the visiting procedure

The procedure of Step 2 along the tree of dyadic intervals, for an abstract visit function `vis`
(supplied by `visit_exists`). The state at `J` records the updates along the path from the root
through `J` (`U`), the updates of the visit of `J` itself (`V`), and whether the branch is
stopped. -/

@[expose] public section

open scoped BigOperators

namespace MultilinearJumps

variable {m : ℕ}

namespace OneIncChain

/-- The model given by a list of updates (applied to `0`). -/
noncomputable def model (b : Fin m → ℤ) (lam : Fin m → ℝ) (U : List (Update m)) :
    Fin m → ℤ → ℝ :=
  U.foldl (applyUpdate b lam) 0

/-- The number of updates of slot `i` in a list. -/
def cnt (U : List (Update m)) (i : Fin m) : ℕ :=
  (U.filter fun up => decide (up.slot = i)).length

/-- State of the procedure at an interval. -/
structure PS (m : ℕ) where
  U : List (Update m)
  V : List (Update m)
  stp : Prop

/-- The data of the procedure. -/
structure Cfg (m : ℕ) where
  b : Fin m → ℤ
  lam : Fin m → ℝ
  T : Fin m → ℕ
  vis : Finset ℤ → (Fin m → ℤ → ℝ) → List (Update m)
  P : Finset ℤ
  C₀ : ℝ
  pstar : ℝ
  a : Fin m → ℝ
  v : Fin m → ℤ → ℝ

/-- The initial state before the root. -/
def rootPS : PS m := ⟨[], [], False⟩

open Classical in
/-- One step: visit `J` from the state `s` of its parent, unless that branch is stopped. -/
noncomputable def Cfg.step (c : Cfg m) (J : Finset ℤ) (s : PS m) : PS m :=
  ⟨s.U ++ (if s.stp then [] else c.vis J (model c.b c.lam s.U)),
    if s.stp then [] else c.vis J (model c.b c.lam s.U),
    s.stp ∨ ∃ i, c.T i < cnt (s.U ++ (if s.stp then [] else c.vis J (model c.b c.lam s.U))) i⟩

open Classical in
/-- The state at `J`: the step applied to the state of the parent. -/
noncomputable def Cfg.pst (c : Cfg m) (J : Finset ℤ) : PS m :=
  c.step J (if h : ∃ K, Covers c.P J K then c.pst h.choose else rootPS)
termination_by c.P.card - J.card
decreasing_by
  have h1 := h.choose_spec.card_le
  have h2 := h.choose_spec.card_lt
  omega

open Classical in
/-- The state of the parent. -/
noncomputable def Cfg.inn (c : Cfg m) (J : Finset ℤ) : PS m :=
  if h : ∃ K, Covers c.P J K then c.pst h.choose else rootPS

theorem Cfg.pst_eq (c : Cfg m) (J : Finset ℤ) : c.pst J = c.step J (c.inn J) := by
  rw [Cfg.pst]
  rfl

/-- The updates along the path from the root through `J`. -/
noncomputable def Cfg.U (c : Cfg m) (J : Finset ℤ) : List (Update m) := (c.pst J).U

/-- The updates of the visit of `J`. -/
noncomputable def Cfg.V (c : Cfg m) (J : Finset ℤ) : List (Update m) := (c.pst J).V

/-- The branch through `J` is stopped. -/
noncomputable def Cfg.stp (c : Cfg m) (J : Finset ℤ) : Prop := (c.pst J).stp

/-- The updates along the path to the parent of `J`. -/
noncomputable def Cfg.Uin (c : Cfg m) (J : Finset ℤ) : List (Update m) := (c.inn J).U

/-- The branch through the parent of `J` is stopped. -/
noncomputable def Cfg.stpin (c : Cfg m) (J : Finset ℤ) : Prop := (c.inn J).stp

theorem Cfg.inn_cov (c : Cfg m) (hP : Paper.IsDyadicRoot c.P) {J K : Finset ℤ}
    (h : Covers c.P J K) : c.inn J = c.pst K := by
  have hex : ∃ K, Covers c.P J K := ⟨K, h⟩
  rw [Cfg.inn, dite_eq_left_of_eq_true (eq_true hex), Covers.unique hP hex.choose_spec h]

theorem Cfg.inn_root (c : Cfg m) : c.inn c.P = rootPS := by
  have : ¬ ∃ K, Covers c.P c.P K := fun ⟨_, h⟩ => h.ne_root rfl
  rw [Cfg.inn, dite_eq_right_of_eq_false (eq_false this)]

open Classical in
theorem Cfg.V_eq (c : Cfg m) (J : Finset ℤ) :
    c.V J = if c.stpin J then [] else c.vis J (model c.b c.lam (c.Uin J)) := by
  unfold Cfg.V Cfg.stpin Cfg.Uin
  rw [Cfg.pst_eq]
  rfl

theorem Cfg.U_eq (c : Cfg m) (J : Finset ℤ) : c.U J = c.Uin J ++ c.V J := by
  unfold Cfg.U Cfg.Uin Cfg.V
  rw [Cfg.pst_eq]
  rfl

theorem Cfg.stp_iff (c : Cfg m) (J : Finset ℤ) :
    c.stp J ↔ c.stpin J ∨ ∃ i, c.T i < cnt (c.U J) i := by
  unfold Cfg.stp Cfg.stpin Cfg.U
  rw [Cfg.pst_eq]
  exact Iff.rfl

theorem Cfg.Uin_cov (c : Cfg m) (hP : Paper.IsDyadicRoot c.P) {J K : Finset ℤ}
    (h : Covers c.P J K) : c.Uin J = c.U K := by
  rw [Cfg.Uin, c.inn_cov hP h]; rfl

theorem Cfg.stpin_cov (c : Cfg m) (hP : Paper.IsDyadicRoot c.P) {J K : Finset ℤ}
    (h : Covers c.P J K) : c.stpin J ↔ c.stp K := by
  rw [Cfg.stpin, c.inn_cov hP h]; rfl

theorem Cfg.Uin_root (c : Cfg m) : c.Uin c.P = [] := by
  rw [Cfg.Uin, c.inn_root]; rfl

theorem Cfg.stpin_root (c : Cfg m) : ¬ c.stpin c.P := by
  rw [Cfg.stpin, c.inn_root]; exact id

end OneIncChain

end MultilinearJumps

end
