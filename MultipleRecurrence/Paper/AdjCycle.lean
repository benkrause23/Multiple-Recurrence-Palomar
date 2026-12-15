module

public import MultipleRecurrence.Paper.AdjGroup
public import MultipleRecurrence.Analysis.CyclicDual
public import MultipleRecurrence.Paper.EmbedCycle

/-! # The grouped cyclic dual functions (Proposition `adj`)
The signed adjoint and the per-group cyclic dual functions as averages over the centers `E`,
and the `L^1` bound for the error of replacing the constraints by the group tests. -/

@[expose] public section

open OAI.Erdos3
open scoped TensorProduct BigOperators

namespace MultilinearJumps

namespace AdjProof

variable {k : ℕ}

/-- embedding of the interval into the cycle -/
def embD (n : ℕ) (lo x : ℤ) : ZMod n := ((x - lo : ℤ) : ZMod n)
def backD (n : ℕ) [NeZero n] (lo : ℤ) (z : ZMod n) : ℤ := lo + (z.val : ℤ)
noncomputable def muD (n : ℕ) [NeZero n] (lo : ℤ) (E : Finset ℤ) (z : ZMod n) : ℝ :=
  if backD n lo z ∈ E then (n : ℝ) / E.card else 0
noncomputable def chiT (n : ℕ) [NeZero n] (C₀ : ℝ) (lo hi : ℤ) (N : ℤ → ℕ)
    (χ : ℤ → ℝ) (z : ZMod n) : ℝ :=
  χ (backD n lo z) * ((hi - lo + 1).toNat : ℕ) / (C₀ * N (backD n lo z))
noncomputable def utD (n : ℕ) [NeZero n] (b : Fin (k + 1) → ℤ) (i : Fin (k + 1)) (lo hi : ℤ)
    (u : Fin (k + 1) → ℤ → ℝ) (j : Fin (k + 1)) (z : ZMod n) : ℝ :=
  if ((b j : ZMod n) * (b i : ZMod n)⁻¹ * z).val < (hi - lo + 1).toNat then
    u j (backD n lo ((b j : ZMod n) * (b i : ZMod n)⁻¹ * z)) else 0
def cD (n : ℕ) (b : Fin (k + 1) → ℤ) (i j : Fin (k + 1)) : ZMod n :=
  (b i : ZMod n) * (b j : ZMod n)⁻¹ - 1

lemma sum_mu (n : ℕ) [NeZero n] {lo hi : ℤ} {E : Finset ℤ} (hE : E.Nonempty)
    (hEI : E ⊆ Finset.Icc lo hi) (hn : hi - lo + 1 < n) (G : ZMod n → ℝ) :
    (n : ℝ)⁻¹ * ∑ z, muD n lo E z * G z = (E.card : ℝ)⁻¹ * ∑ x ∈ E, G (embD n lo x) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have h1 : ∑ z, muD n lo E z * G z = ∑ z ∈ Finset.univ.filter (fun z : ZMod n => backD n lo z ∈ E),
      (n : ℝ) / E.card * G z := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : backD n lo z ∈ E
    · simp [hz, muD]
    · simp [hz, muD]
  rw [h1]
  have h2 : ∑ z ∈ Finset.univ.filter (fun z : ZMod n => backD n lo z ∈ E),
      (n : ℝ) / E.card * G z = ∑ x ∈ E, (n : ℝ) / E.card * G (embD n lo x) := by
    refine Finset.sum_nbij' (backD n lo) (embD n lo) ?_ ?_ ?_ ?_ ?_
    · intro z hz; simpa using hz
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := Finset.mem_Icc.mp (hEI hx)
      rw [backD, embD, EmbedCycle.back_emb n hn this.1 this.2]; exact hx
    · intro z _
      simp only [backD, embD]
      push_cast
      simp
    · intro x hx
      have := Finset.mem_Icc.mp (hEI hx)
      exact EmbedCycle.back_emb n hn this.1 this.2
    · intro z hz
      have : embD n lo (backD n lo z) = z := by
        simp only [backD, embD]
        push_cast
        simp
      rw [this]
  rw [h2, ← Finset.mul_sum]
  have : (E.card : ℝ) ≠ 0 := by exact_mod_cast hE.card_pos.ne'
  field_simp


lemma prod_erase_eq {α : Type*} [CommMonoid α] (i : Fin (k + 1)) (f : Fin (k + 1) → α) :
    ∏ j ∈ Finset.univ.erase i, f j = ∏ j : Fin k, f (i.succAbove j) := by
  classical
  have h1 := Fin.prod_univ_succAbove (fun j => if j = i then (1 : α) else f j) i
  simp only [↓reduceIte, one_mul] at h1
  have h2 : ∏ j : Fin k, (if i.succAbove j = i then (1 : α) else f (i.succAbove j)) =
      ∏ j : Fin k, f (i.succAbove j) :=
    Finset.prod_congr rfl fun j _ => by simp [Fin.succAbove_ne]
  rw [h2] at h1
  rw [← h1, ← Finset.prod_erase Finset.univ (f := fun j => if j = i then (1 : α) else f j)
    (a := i) (by simp)]
  exact Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]


/-- Hypotheses of the embedding. -/
structure Setup (b : Fin (k + 1) → ℤ) (i : Fin (k + 1)) (C₀ : ℝ) (lo hi : ℤ) (E : Finset ℤ)
    (N : ℤ → ℕ) (n : ℕ) : Prop where
  hC₀ : 0 < C₀
  hb0 : ∀ j, b j ≠ 0
  hE : E.Nonempty
  hEI : E ⊆ Finset.Icc lo hi
  hN : ∀ x ∈ E, Paper.Admissible b C₀ (Finset.Icc lo hi) x (N x)
  hn : hi - lo + 1 < n
  hnb : ∀ j, |b j| < n
  hnd : ∀ j j', |b j - b j'| < n

/-- The weight of the center `x` seen from `y`. -/
noncomputable def Wt (n : ℕ) [NeZero n] (b : Fin (k + 1) → ℤ) (i : Fin (k + 1)) (C₀ : ℝ)
    (lo hi : ℤ) (N : ℤ → ℕ) (χ : ℤ → ℝ) (u : Fin (k + 1) → ℤ → ℝ) (x y : ℤ) : ℝ :=
  chiT n C₀ lo hi N χ (embD n lo x) *
    ∏ j ∈ Finset.univ.erase i, utD n b i lo hi u j (embD n lo y + cD n b i j * embD n lo x)

lemma back_embD {n : ℕ} [NeZero n] {lo hi : ℤ} (hn : hi - lo + 1 < n) {x : ℤ} (hx1 : lo ≤ x)
    (hx2 : x ≤ hi) : backD n lo (embD n lo x) = x :=
  EmbedCycle.back_emb n hn hx1 hx2

lemma signedAdjoint_eq_Esum {n : ℕ} [Fact n.Prime] {b : Fin (k + 1) → ℤ} {i : Fin (k + 1)}
    {C₀ : ℝ} {lo hi : ℤ} {E : Finset ℤ} {N : ℤ → ℕ} (S : Setup b i C₀ lo hi E N n)
    (χ : ℤ → ℝ) (u : Fin (k + 1) → ℤ → ℝ) {y : ℤ} (hy : y ∈ Finset.Icc lo hi) :
    signedAdjoint b i (Finset.Icc lo hi) E N χ u y =
      C₀ * ((E.card : ℝ)⁻¹ * ∑ x ∈ E, kappa (b i) x (N x) y * Wt n b i C₀ lo hi N χ u x y) := by
  have h := signedAdjoint_eq_cyclic b S.hb0 i S.hC₀ S.hEI N S.hN n S.hn S.hnb χ u y hy
  have h' : signedAdjoint b i (Finset.Icc lo hi) E N χ u y =
      C₀ * ((n : ℝ)⁻¹ * ∑ z : ZMod n, muD n lo E z *
        (chiT n C₀ lo hi N χ z * kappa (b i) (backD n lo z) (N (backD n lo z)) y *
          ∏ j ∈ Finset.univ.erase i,
            utD n b i lo hi u j (embD n lo y + cD n b i j * z))) := by
    rw [h]
    congr 3
    funext z
    exact (by intros; ring : ∀ a b c d : ℝ, a * b * c * d = a * (b * c * d)) _ _ _ _
  rw [h', sum_mu n S.hE S.hEI S.hn]
  have hs : ∑ x ∈ E, (chiT n C₀ lo hi N χ (embD n lo x) *
      kappa (b i) (backD n lo (embD n lo x)) (N (backD n lo (embD n lo x))) y *
        ∏ j ∈ Finset.univ.erase i,
          utD n b i lo hi u j (embD n lo y + cD n b i j * embD n lo x)) =
      ∑ x ∈ E, kappa (b i) x (N x) y * Wt n b i C₀ lo hi N χ u x y := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxI := Finset.mem_Icc.mp (S.hEI hx)
    rw [back_embD S.hn hxI.1 hxI.2]
    simp only [Wt]
    ring
  rw [hs]


/-- The center weight restricted to one group. -/
noncomputable def chiG (n : ℕ) [NeZero n] (b : Fin (k + 1) → ℤ) (i : Fin (k + 1)) (C₀ : ℝ)
    (lo hi : ℤ) (E : Finset ℤ) (N : ℤ → ℕ) (M0 : ℕ) (χ : ℤ → ℝ) (γ : ℕ × ℕ × ℕ)
    (z : ZMod n) : ℝ :=
  if backD n lo z ∈ E ∧
      grpOf (b i) lo (hi - lo + 1) M0 (backD n lo z) (N (backD n lo z)) = γ then
    chiT n C₀ lo hi N χ z else 0

/-- The cyclic dual function of one group. -/
noncomputable def cycG (n : ℕ) [NeZero n] (b : Fin (k + 1) → ℤ) (i : Fin (k + 1)) (C₀ : ℝ)
    (lo hi : ℤ) (E : Finset ℤ) (N : ℤ → ℕ) (M0 : ℕ) (χ : ℤ → ℝ) (u : Fin (k + 1) → ℤ → ℝ)
    (γ : ℕ × ℕ × ℕ) : ZMod n → ℝ :=
  cycD (fun j : Fin k => (((cD n b i (i.succAbove j)).val : ℕ) : ℤ)) (muD n lo E)
    (chiG n b i C₀ lo hi E N M0 χ γ) (fun j => utD n b i lo hi u (i.succAbove j))

lemma cycG_eq {n : ℕ} [Fact n.Prime] {b : Fin (k + 1) → ℤ} {i : Fin (k + 1)}
    {C₀ : ℝ} {lo hi : ℤ} {E : Finset ℤ} {N : ℤ → ℕ} (S : Setup b i C₀ lo hi E N n) (M0 : ℕ)
    (χ : ℤ → ℝ) (u : Fin (k + 1) → ℤ → ℝ) (γ : ℕ × ℕ × ℕ) (y : ℤ) :
    cycG n b i C₀ lo hi E N M0 χ u γ (embD n lo y) =
      (E.card : ℝ)⁻¹ * ∑ x ∈ E,
        (if grpOf (b i) lo (hi - lo + 1) M0 x (N x) = γ then (1 : ℝ) else 0) *
          Wt n b i C₀ lo hi N χ u x y := by
  unfold cycG cycD
  have h1 : ∀ z : ZMod n, muD n lo E z * chiG n b i C₀ lo hi E N M0 χ γ z *
      ∏ j : Fin k, utD n b i lo hi u (i.succAbove j)
        (embD n lo y + (((cD n b i (i.succAbove j)).val : ℕ) : ℤ) • z) =
      muD n lo E z * (chiG n b i C₀ lo hi E N M0 χ γ z *
      ∏ j ∈ Finset.univ.erase i, utD n b i lo hi u j (embD n lo y + cD n b i j * z)) := by
    intro z
    rw [mul_assoc, prod_erase_eq i (fun j => utD n b i lo hi u j (embD n lo y + cD n b i j * z))]
    simp only [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  simp only [h1]
  rw [sum_mu n S.hE S.hEI S.hn (fun z => chiG n b i C₀ lo hi E N M0 χ γ z *
      ∏ j ∈ Finset.univ.erase i, utD n b i lo hi u j (embD n lo y + cD n b i j * z))]
  have hs : ∑ x ∈ E, (chiG n b i C₀ lo hi E N M0 χ γ (embD n lo x) *
      ∏ j ∈ Finset.univ.erase i,
        utD n b i lo hi u j (embD n lo y + cD n b i j * embD n lo x)) =
      ∑ x ∈ E, (if grpOf (b i) lo (hi - lo + 1) M0 x (N x) = γ then (1 : ℝ) else 0) *
        Wt n b i C₀ lo hi N χ u x y := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxI := Finset.mem_Icc.mp (S.hEI hx)
    simp only [chiG, Wt, back_embD S.hn hxI.1 hxI.2, hx, true_and]
    split_ifs <;> simp
  rw [hs]


lemma abs_chiT_le {n : ℕ} [NeZero n] {b : Fin (k + 1) → ℤ} {C₀ : ℝ}
    {lo hi : ℤ} {E : Finset ℤ} {N : ℤ → ℕ} (hC₀ : 0 < C₀)
    (hN : ∀ x ∈ E, Paper.Admissible b C₀ (Finset.Icc lo hi) x (N x))
    (hn : hi - lo + 1 < n) (hEI : E ⊆ Finset.Icc lo hi)
    (χ : ℤ → ℝ) (hχ : ∀ x ∈ E, |χ x| ≤ 1) {x : ℤ} (hx : x ∈ E) :
    |chiT n C₀ lo hi N χ (embD n lo x)| ≤ 1 := by
  have hxI := Finset.mem_Icc.mp (hEI hx)
  have := embedded_center_weight_le_one b hC₀ (E := E) N hN (fun x => if x ∈ E then χ x else 0)
    (fun x => by
      split_ifs with h
      · exact hχ x h
      · simp) x hx
  simp only [hx, ↓reduceIte] at this
  simpa only [chiT, back_embD hn hxI.1 hxI.2] using this

lemma abs_utD_le {n : ℕ} [Fact n.Prime] {b : Fin (k + 1) → ℤ} {i j : Fin (k + 1)} {lo hi : ℤ}
    (u : Fin (k + 1) → ℤ → ℝ) (hu : j ≠ i → ∀ y ∈ Finset.Icc lo hi, |u j y| ≤ 1) (hji : j ≠ i)
    (z : ZMod n) : |utD n b i lo hi u j z| ≤ 1 := by
  unfold utD
  split_ifs with h
  · apply hu hji
    rw [Finset.mem_Icc, backD]
    constructor
    · omega
    · have : ((((b j : ZMod n) * (b i : ZMod n)⁻¹ * z).val : ℕ) : ℤ) < hi - lo + 1 := by
        have := Int.lt_toNat.mp h
        omega
      omega
  · simp


lemma abs_Wt_le {n : ℕ} [Fact n.Prime] {b : Fin (k + 1) → ℤ} {i : Fin (k + 1)}
    {C₀ : ℝ} {lo hi : ℤ} {E : Finset ℤ} {N : ℤ → ℕ} (S : Setup b i C₀ lo hi E N n)
    (χ : ℤ → ℝ) (hχ : ∀ x ∈ E, |χ x| ≤ 1) (u : Fin (k + 1) → ℤ → ℝ)
    (hu : ∀ j, j ≠ i → ∀ y ∈ Finset.Icc lo hi, |u j y| ≤ 1) {x : ℤ} (hx : x ∈ E) (y : ℤ) :
    |Wt n b i C₀ lo hi N χ u x y| ≤ 1 := by
  unfold Wt
  rw [abs_mul, Finset.abs_prod]
  have h1 := abs_chiT_le S.hC₀ S.hN S.hn S.hEI χ hχ hx
  have h2 : ∏ j ∈ Finset.univ.erase i,
      |utD n b i lo hi u j (embD n lo y + cD n b i j * embD n lo x)| ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun j hj =>
    abs_utD_le u (hu j) (Finset.ne_of_mem_erase hj) _
  calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- The error between the signed adjoint and the sum of the group duals times their tests. -/
noncomputable def adjErr (n : ℕ) [NeZero n] (b : Fin (k + 1) → ℤ) (i : Fin (k + 1)) (C₀ : ℝ)
    (lo hi : ℤ) (E : Finset ℤ) (N : ℤ → ℕ) (M0 : ℕ) (χ : ℤ → ℝ) (u : Fin (k + 1) → ℤ → ℝ)
    (T : Finset (ℕ × ℕ × ℕ)) (y : ℤ) : ℝ :=
  signedAdjoint b i (Finset.Icc lo hi) E N χ u y -
    ∑ γ ∈ T, grpTest (b i) lo (hi - lo + 1) M0 γ y *
      (C₀ * cycG n b i C₀ lo hi E N M0 χ u γ (embD n lo y))

lemma adjErr_le {n : ℕ} [Fact n.Prime] {b : Fin (k + 1) → ℤ} {i : Fin (k + 1)}
    {C₀ : ℝ} {lo hi : ℤ} {E : Finset ℤ} {N : ℤ → ℕ} (S : Setup b i C₀ lo hi E N n)
    (χ : ℤ → ℝ) (hχ : ∀ x ∈ E, |χ x| ≤ 1) (u : Fin (k + 1) → ℤ → ℝ)
    (hu : ∀ j, j ≠ i → ∀ y ∈ Finset.Icc lo hi, |u j y| ≤ 1) {M0 : ℕ} (hM : 0 < M0)
    (T : Finset (ℕ × ℕ × ℕ))
    (hT : ∀ x ∈ E, grpOf (b i) lo (hi - lo + 1) M0 x (N x) ∈ T) {y : ℤ}
    (hy : y ∈ Finset.Icc lo hi) :
    |adjErr n b i C₀ lo hi E N M0 χ u T y| ≤ C₀ * ((E.card : ℝ)⁻¹ * ∑ x ∈ E,
      (if 2 * (hi - lo + 1) ≤ |y - x| * M0 ∧
          2 * (hi - lo + 1) ≤ |y - (x + b i * N x)| * M0 then (0 : ℝ) else 1)) := by
  have hEpos : (0 : ℝ) < E.card := by exact_mod_cast S.hE.card_pos
  have hsum : ∑ γ ∈ T, grpTest (b i) lo (hi - lo + 1) M0 γ y *
      (C₀ * cycG n b i C₀ lo hi E N M0 χ u γ (embD n lo y)) =
      C₀ * ((E.card : ℝ)⁻¹ * ∑ x ∈ E, grpTest (b i) lo (hi - lo + 1) M0
        (grpOf (b i) lo (hi - lo + 1) M0 x (N x)) y * Wt n b i C₀ lo hi N χ u x y) := by
    have h1 : ∀ γ ∈ T, grpTest (b i) lo (hi - lo + 1) M0 γ y *
        (C₀ * cycG n b i C₀ lo hi E N M0 χ u γ (embD n lo y)) =
        C₀ * ((E.card : ℝ)⁻¹ * ∑ x ∈ E, (if grpOf (b i) lo (hi - lo + 1) M0 x (N x) = γ then
          grpTest (b i) lo (hi - lo + 1) M0 γ y else 0) * Wt n b i C₀ lo hi N χ u x y) := by
      intro γ _
      rw [cycG_eq S M0 χ u γ y]
      have : ∑ x ∈ E, (if grpOf (b i) lo (hi - lo + 1) M0 x (N x) = γ then
          grpTest (b i) lo (hi - lo + 1) M0 γ y else 0) * Wt n b i C₀ lo hi N χ u x y =
          grpTest (b i) lo (hi - lo + 1) M0 γ y * ∑ x ∈ E,
          (if grpOf (b i) lo (hi - lo + 1) M0 x (N x) = γ then (1 : ℝ) else 0) *
            Wt n b i C₀ lo hi N χ u x y := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs <;> simp
      rw [this]; ring
    have h2 : ∀ x ∈ E, ∑ γ ∈ T, (if grpOf (b i) lo (hi - lo + 1) M0 x (N x) = γ then
          grpTest (b i) lo (hi - lo + 1) M0 γ y else 0) * Wt n b i C₀ lo hi N χ u x y =
          grpTest (b i) lo (hi - lo + 1) M0 (grpOf (b i) lo (hi - lo + 1) M0 x (N x)) y *
            Wt n b i C₀ lo hi N χ u x y := by
      intro x hx
      rw [← Finset.sum_mul, Finset.sum_ite_eq T]
      simp [hT x hx]
    calc ∑ γ ∈ T, grpTest (b i) lo (hi - lo + 1) M0 γ y *
          (C₀ * cycG n b i C₀ lo hi E N M0 χ u γ (embD n lo y))
        = ∑ γ ∈ T, C₀ * ((E.card : ℝ)⁻¹ * ∑ x ∈ E,
            (if grpOf (b i) lo (hi - lo + 1) M0 x (N x) = γ then
            grpTest (b i) lo (hi - lo + 1) M0 γ y else 0) * Wt n b i C₀ lo hi N χ u x y) :=
          Finset.sum_congr rfl h1
      _ = C₀ * ((E.card : ℝ)⁻¹ * ∑ x ∈ E, ∑ γ ∈ T,
            (if grpOf (b i) lo (hi - lo + 1) M0 x (N x) = γ then
            grpTest (b i) lo (hi - lo + 1) M0 γ y else 0) * Wt n b i C₀ lo hi N χ u x y) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
      _ = _ := by rw [Finset.sum_congr rfl h2]
  unfold adjErr
  rw [signedAdjoint_eq_Esum S χ u hy, hsum, ← mul_sub, ← mul_sub, abs_mul, abs_mul,
    abs_of_pos S.hC₀, abs_of_pos (inv_pos.2 hEpos)]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hEpos).le) S.hC₀.le
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x hx => ?_)
  rw [← sub_mul, abs_mul]
  have hW := abs_Wt_le S χ hχ u hu hx y
  have hkg : |kappa (b i) x (N x) y - grpTest (b i) lo (hi - lo + 1) M0
      (grpOf (b i) lo (hi - lo + 1) M0 x (N x)) y| ≤ 1 := by
    have h1 := kappa_mem (b i) x (N x) y
    have h2 := grpTest_mem (b i) lo (hi - lo + 1) M0 (grpOf (b i) lo (hi - lo + 1) M0 x (N x)) y
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  split_ifs with hfar
  · have hxI := Finset.mem_Icc.mp (S.hEI hx)
    obtain ⟨hNpos, -, hxN, -⟩ := S.hN x hx
    have hx'I := Finset.mem_Icc.mp (hxN i)
    have hyI := Finset.mem_Icc.mp hy
    rw [kappa_eq_grpTest_of_far (lo := lo) (H := hi - lo + 1) (S.hb0 i) (by omega) hM hNpos
      (by omega) (by omega) (by omega)
      hfar.1 hfar.2]
    simp
  · calc _ ≤ 1 * 1 := mul_le_mul hkg hW (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1


lemma sum_near_le (c₁ c₂ H : ℤ) {M0 : ℕ} (hM : 0 < M0) (hH : 0 < H) (I : Finset ℤ) :
    ∑ y ∈ I, (if 2 * H ≤ |y - c₁| * M0 ∧ 2 * H ≤ |y - c₂| * M0 then (0 : ℝ) else 1) ≤
      2 * (4 * (H : ℝ) / M0 + 1) := by
  have h1 : ∑ y ∈ I, (if 2 * H ≤ |y - c₁| * M0 ∧ 2 * H ≤ |y - c₂| * M0 then (0 : ℝ) else 1) =
      ((I.filter (fun y => ¬ (2 * H ≤ |y - c₁| * M0 ∧ 2 * H ≤ |y - c₂| * M0))).card : ℝ) := by
    rw [Finset.natCast_card_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> simp_all
  rw [h1]
  have hsub : I.filter (fun y => ¬ (2 * H ≤ |y - c₁| * M0 ∧ 2 * H ≤ |y - c₂| * M0)) ⊆
      I.filter (fun y => |y - c₁| * M0 < 2 * H) ∪ I.filter (fun y => |y - c₂| * M0 < 2 * H) := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_union] at hy ⊢
    obtain ⟨hyI, hn⟩ := hy
    rw [not_and_or] at hn
    rcases hn with h | h
    · exact Or.inl ⟨hyI, not_le.1 h⟩
    · exact Or.inr ⟨hyI, not_le.1 h⟩
  calc _ ≤ (((I.filter (fun y => |y - c₁| * M0 < 2 * H) ∪
        I.filter (fun y => |y - c₂| * M0 < 2 * H)).card : ℕ) : ℝ) :=
        Nat.cast_le.2 (Finset.card_le_card hsub)
    _ ≤ ((I.filter (fun y => |y - c₁| * M0 < 2 * H)).card : ℝ) +
        ((I.filter (fun y => |y - c₂| * M0 < 2 * H)).card : ℝ) := by
        exact_mod_cast Finset.card_union_le _ _
    _ ≤ _ := by
        have := card_near_le c₁ H hM hH I
        have := card_near_le c₂ H hM hH I
        linarith


lemma adjErr_bounds {n : ℕ} [Fact n.Prime] {b : Fin (k + 1) → ℤ} {i : Fin (k + 1)}
    {C₀ : ℝ} {lo hi : ℤ} {E : Finset ℤ} {N : ℤ → ℕ} (S : Setup b i C₀ lo hi E N n)
    (χ : ℤ → ℝ) (hχ : ∀ x ∈ E, |χ x| ≤ 1) (u : Fin (k + 1) → ℤ → ℝ)
    (hu : ∀ j, j ≠ i → ∀ y ∈ Finset.Icc lo hi, |u j y| ≤ 1) {M0 : ℕ} (hM : 0 < M0)
    (T : Finset (ℕ × ℕ × ℕ))
    (hT : ∀ x ∈ E, grpOf (b i) lo (hi - lo + 1) M0 x (N x) ∈ T) :
    (∀ y ∈ Finset.Icc lo hi, |adjErr n b i C₀ lo hi E N M0 χ u T y| ≤ C₀) ∧
    ∑ y ∈ Finset.Icc lo hi, |adjErr n b i C₀ lo hi E N M0 χ u T y| ≤
      C₀ * (8 * ((hi - lo + 1 : ℤ) : ℝ) / M0 + 2) := by
  have hEpos : (0 : ℝ) < E.card := by exact_mod_cast S.hE.card_pos
  have hH : 0 < hi - lo + 1 := by
    obtain ⟨x, hx⟩ := S.hE
    have := Finset.mem_Icc.mp (S.hEI hx)
    omega
  have hle := fun y hy => adjErr_le S χ hχ u hu hM T hT (y := y) hy
  constructor
  · intro y hy
    refine (hle y hy).trans ?_
    have : ∑ x ∈ E, (if 2 * (hi - lo + 1) ≤ |y - x| * (M0 : ℤ) ∧
          2 * (hi - lo + 1) ≤ |y - (x + b i * N x)| * (M0 : ℤ) then (0 : ℝ) else 1) ≤ E.card := by
      calc _ ≤ ∑ x ∈ E, (1 : ℝ) := Finset.sum_le_sum fun x _ => by split_ifs <;> simp
        _ = E.card := by simp
    calc C₀ * ((E.card : ℝ)⁻¹ * _) ≤ C₀ * ((E.card : ℝ)⁻¹ * E.card) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this (inv_pos.2 hEpos).le) S.hC₀.le
      _ = C₀ := by field_simp
  · calc ∑ y ∈ Finset.Icc lo hi, |adjErr n b i C₀ lo hi E N M0 χ u T y|
        ≤ ∑ y ∈ Finset.Icc lo hi, C₀ * ((E.card : ℝ)⁻¹ * ∑ x ∈ E,
          (if 2 * (hi - lo + 1) ≤ |y - x| * (M0 : ℤ) ∧
            2 * (hi - lo + 1) ≤ |y - (x + b i * N x)| * (M0 : ℤ) then (0 : ℝ) else 1)) :=
          Finset.sum_le_sum hle
      _ = C₀ * ((E.card : ℝ)⁻¹ * ∑ x ∈ E, ∑ y ∈ Finset.Icc lo hi,
          (if 2 * (hi - lo + 1) ≤ |y - x| * (M0 : ℤ) ∧
            2 * (hi - lo + 1) ≤ |y - (x + b i * N x)| * (M0 : ℤ) then (0 : ℝ) else 1)) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
      _ ≤ C₀ * ((E.card : ℝ)⁻¹ * ∑ x ∈ E, (2 * (4 * ((hi - lo + 1 : ℤ) : ℝ) / M0 + 1))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun x _ => sum_near_le x (x + b i * N x) (hi - lo + 1) hM hH _)
            (inv_pos.2 hEpos).le) S.hC₀.le
      _ = C₀ * (8 * ((hi - lo + 1 : ℤ) : ℝ) / M0 + 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          field_simp
          ring


lemma bi_ne_zero {n : ℕ} [Fact n.Prime] {b : Fin (k + 1) → ℤ} {i : Fin (k + 1)}
    {C₀ : ℝ} {lo hi : ℤ} {E : Finset ℤ} {N : ℤ → ℕ} (S : Setup b i C₀ lo hi E N n)
    (j : Fin (k + 1)) : (b j : ZMod n) ≠ 0 :=
  EmbedCycle.ne_zero_of_abs_lt n (S.hb0 j) (S.hnb j)

lemma cast_eq_of_sub {n : ℕ} [Fact n.Prime] {b : Fin (k + 1) → ℤ} {i : Fin (k + 1)}
    {C₀ : ℝ} {lo hi : ℤ} {E : Finset ℤ} {N : ℤ → ℕ} (S : Setup b i C₀ lo hi E N n)
    (hinj : Function.Injective b) {j j' : Fin (k + 1)} (h : (b j : ZMod n) = (b j' : ZMod n)) :
    j = j' := by
  apply hinj
  by_contra hne
  have h0 : ((b j - b j' : ℤ) : ZMod n) = 0 := by push_cast; rw [h]; ring
  have := EmbedCycle.ne_zero_of_abs_lt n (sub_ne_zero.2 hne) (S.hnd j j')
  exact this h0

lemma cD_ne_zero {n : ℕ} [Fact n.Prime] {b : Fin (k + 1) → ℤ} {i : Fin (k + 1)}
    {C₀ : ℝ} {lo hi : ℤ} {E : Finset ℤ} {N : ℤ → ℕ} (S : Setup b i C₀ lo hi E N n)
    (hinj : Function.Injective b) {j : Fin (k + 1)} (hji : j ≠ i) : cD n b i j ≠ 0 := by
  intro h
  unfold cD at h
  have hj := bi_ne_zero S j
  have : (b i : ZMod n) = (b j : ZMod n) := by
    have h2 : (b i : ZMod n) * (b j : ZMod n)⁻¹ = 1 := by linear_combination h
    field_simp at h2
    exact h2
  exact hji (cast_eq_of_sub S hinj this).symm

lemma cD_inj {n : ℕ} [Fact n.Prime] {b : Fin (k + 1) → ℤ} {i : Fin (k + 1)}
    {C₀ : ℝ} {lo hi : ℤ} {E : Finset ℤ} {N : ℤ → ℕ} (S : Setup b i C₀ lo hi E N n)
    (hinj : Function.Injective b) {j j' : Fin (k + 1)} (h : cD n b i j = cD n b i j') :
    j = j' := by
  unfold cD at h
  have hj := bi_ne_zero S j
  have hj' := bi_ne_zero S j'
  have hi := bi_ne_zero S i
  have h2 : (b i : ZMod n) * (b j : ZMod n)⁻¹ = (b i : ZMod n) * (b j' : ZMod n)⁻¹ := by
    linear_combination h
  have h3 : (b j : ZMod n)⁻¹ = (b j' : ZMod n)⁻¹ := mul_left_cancel₀ hi h2
  have h4 : (b j : ZMod n) = (b j' : ZMod n) := inv_injective h3
  exact cast_eq_of_sub S hinj h4

lemma abs_chiG_le {n : ℕ} [Fact n.Prime] {b : Fin (k + 1) → ℤ} {i : Fin (k + 1)}
    {C₀ : ℝ} {lo hi : ℤ} {E : Finset ℤ} {N : ℤ → ℕ} (S : Setup b i C₀ lo hi E N n) (M0 : ℕ)
    (χ : ℤ → ℝ) (hχ : ∀ x ∈ E, |χ x| ≤ 1) (γ : ℕ × ℕ × ℕ) (z : ZMod n) :
    |chiG n b i C₀ lo hi E N M0 χ γ z| ≤ 1 := by
  unfold chiG
  split_ifs with h
  · have hx := h.1
    have hxI := Finset.mem_Icc.mp (S.hEI hx)
    have hz : embD n lo (backD n lo z) = z := by
      simp only [backD, embD]
      push_cast
      simp
    have := abs_chiT_le S.hC₀ S.hN S.hn S.hEI χ hχ hx
    rwa [hz] at this
  · simp

end AdjProof

end MultilinearJumps

end
