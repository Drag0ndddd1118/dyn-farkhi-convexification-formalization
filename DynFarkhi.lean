import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Disproof of the Dyn–Farkhi Conjecture on Hausdorff Convexification under Minkowski Addition

Pure-Mathlib Lean 4 formalization of the disproof of the Dyn–Farkhi conjecture
(MathDB `#375200` / `ADynFarkhiConvexification`), following Peter van Hintum's symmetric
`A = B` construction in `ℝ³` (`arXiv:2606.10815v1`, Theorem 1.3; general `A ≠ B` disproof due to
Fradelizi, Madiman, Marsiglietti, and Zvavitch, 2018).

For a nonempty compact set `A ⊂ ℝⁿ`, let `convexityDefect(A) = d_H(A, conv(A))`. Dyn and Farkhi
(2005) conjectured that `convexityDefect(A + B)^2 ≤ convexityDefect(A)^2 + convexityDefect(B)^2`
for all nonempty compact `A, B ⊂ ℝⁿ`. We construct an explicit nonempty compact set `A₀ ⊂ ℝ³`
(an equilateral triangle `T ⊂ ℝ² × {0}` augmented by three lifted vertices `vᵢ + (1/10) e₃`) for
which:
- `convexityDefect(A₀) ≤ 1 / 10` (in fact `= 1 / 10`), so `2 * convexityDefect(A₀)^2 ≤ 1 / 50`;
- `1 / 5 ≤ convexityDefect(A₀ + A₀)`, so `convexityDefect(A₀ + A₀)^2 ≥ 1 / 25 > 1 / 50`.

This disproves both the general Dyn–Farkhi conjecture (`DynFarkhiSpec.Target`) and the stronger symmetric
`A = B` variant in dimension `n = 3`.
-/

namespace DynFarkhiSpec

/-- Hausdorff distance from a set to its convex hull. -/
noncomputable def convexityDefect {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  Metric.hausdorffDist A (convexHull ℝ A)

/-- The original Dyn–Farkhi inequality in all positive dimensions. -/
abbrev Conjecture : Prop :=
  ∀ n : ℕ, 0 < n →
    ∀ A B : Set (EuclideanSpace ℝ (Fin n)),
      A.Nonempty → IsCompact A → B.Nonempty → IsCompact B →
        convexityDefect (Set.image2 (· + ·) A B) ^ 2 ≤
          convexityDefect A ^ 2 + convexityDefect B ^ 2

/-- Disprove the general assertion; its low-dimensional cases do not settle this target. -/
abbrev Target : Prop := ¬ Conjecture

end DynFarkhiSpec

namespace DynFarkhi

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Explicit 3D Euclidean point constructor `(x, y, z) ∈ ℝ³`. -/
noncomputable def pt3 (x y z : ℝ) : E3 := WithLp.toLp 2 ![x, y, z]

@[simp] lemma pt3_0 (x y z : ℝ) : (pt3 x y z).ofLp 0 = x := rfl
@[simp] lemma pt3_1 (x y z : ℝ) : (pt3 x y z).ofLp 1 = y := rfl
@[simp] lemma pt3_2 (x y z : ℝ) : (pt3 x y z).ofLp 2 = z := rfl

@[simp] lemma ofLp_add3 (p q : E3) (i : Fin 3) : (p + q).ofLp i = p.ofLp i + q.ofLp i := rfl
@[simp] lemma ofLp_smul3 (c : ℝ) (p : E3) (i : Fin 3) : (c • p).ofLp i = c * p.ofLp i := rfl

lemma ext_pt3 {p q : E3} (h0 : p.ofLp 0 = q.ofLp 0) (h1 : p.ofLp 1 = q.ofLp 1)
    (h2 : p.ofLp 2 = q.ofLp 2) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

lemma dist_sq_eq3 (p q : E3) :
    dist p q ^ 2 =
      (p.ofLp 0 - q.ofLp 0) ^ 2 + (p.ofLp 1 - q.ofLp 1) ^ 2 + (p.ofLp 2 - q.ofLp 2) ^ 2 := by
  rw [dist_eq_norm, PiLp.norm_sq_eq_of_L2]
  simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

lemma sq_sqrt_three : Real.sqrt 3 ^ 2 = 3 :=
  Real.sq_sqrt (by norm_num)

/-- Vertices of the centered unit-circumradius equilateral triangle in `ℝ² × {0} ⊂ ℝ³`. -/
noncomputable def v₁ : E3 := pt3 1 0 0
noncomputable def v₂ : E3 := pt3 (-1 / 2) (Real.sqrt 3 / 2) 0
noncomputable def v₃ : E3 := pt3 (-1 / 2) (-(Real.sqrt 3 / 2)) 0

/-- Vertical unit basis vector `(0, 0, 1) ∈ ℝ³`. -/
noncomputable def e₃ : E3 := pt3 0 0 1

/-- Vertical perturbation scale `ε = 1 / 10 < 1 / 3³` (we choose `1 / 10`, since `2 * ε = 1 / 5 < 1 / 2`). -/
noncomputable def ε : ℝ := 1 / 10

/-- Witness point `(0, 0, 2ε) = (0, 0, 1/5) ∈ conv(A₀ + A₀)` realizing distance `≥ 1/5` from `A₀ + A₀`. -/
noncomputable def pStar : E3 := pt3 0 0 (2 * ε)

/-- The horizontal equilateral triangle `T = conv{v₁, v₂, v₃} ⊂ ℝ² × {0}`. -/
def T : Set E3 :=
  {x | ∃ l₁ l₂ l₃ : ℝ, 0 ≤ l₁ ∧ 0 ≤ l₂ ∧ 0 ≤ l₃ ∧ l₁ + l₂ + l₃ = 1 ∧
    x = l₁ • v₁ + l₂ • v₂ + l₃ • v₃}

/-- The three vertically lifted apexes `{v₁ + ε e₃, v₂ + ε e₃, v₃ + ε e₃}`. -/
def V_top : Set E3 :=
  {v₁ + ε • e₃, v₂ + ε • e₃, v₃ + ε • e₃}

/-- Van Hintum's symmetric `n = 3` counterexample `A₀ = T ∪ V_top ⊂ ℝ³`. -/
def A₀ : Set E3 := T ∪ V_top

lemma v₁_mem_T : v₁ ∈ T :=
  ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩

lemma v₂_mem_T : v₂ ∈ T :=
  ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩

lemma v₃_mem_T : v₃ ∈ T :=
  ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩

lemma convex_T : Convex ℝ T := by
  rintro x ⟨l₁, l₂, l₃, hl₁, hl₂, hl₃, hlsum, rfl⟩
  rintro y ⟨m₁, m₂, m₃, hm₁, hm₂, hm₃, hmsum, rfl⟩
  intro a b ha hb hab
  refine ⟨a * l₁ + b * m₁, a * l₂ + b * m₂, a * l₃ + b * m₃,
    by positivity, by positivity, by positivity, by nlinarith, ?_⟩
  apply ext_pt3 <;> simp <;> ring

lemma T_eq_convexHull : T = convexHull ℝ ({v₁, v₂, v₃} : Set E3) := by
  apply Set.Subset.antisymm
  · rintro x ⟨l₁, l₂, l₃, hl₁, hl₂, hl₃, hsum, rfl⟩
    let w : Fin 3 → ℝ := ![l₁, l₂, l₃]
    let z : Fin 3 → E3 := ![v₁, v₂, v₃]
    have hw0 : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := by
      intro i _; fin_cases i <;> simp [w, hl₁, hl₂, hl₃]
    have hw1 : ∑ i ∈ (Finset.univ : Finset (Fin 3)), w i = 1 := by
      simpa [w, Fin.sum_univ_three, add_assoc] using hsum
    have hz : ∀ i ∈ (Finset.univ : Finset (Fin 3)), z i ∈ convexHull ℝ ({v₁, v₂, v₃} : Set E3) := by
      intro i _
      apply subset_convexHull ℝ ({v₁, v₂, v₃} : Set E3)
      fin_cases i <;> simp [z]
    have hmem := (convex_convexHull ℝ ({v₁, v₂, v₃} : Set E3)).sum_mem hw0 hw1 hz
    simpa [w, z, Fin.sum_univ_three, add_assoc] using hmem
  · refine convexHull_min ?_ convex_T
    rintro x (rfl | rfl | rfl)
    · exact v₁_mem_T
    · exact v₂_mem_T
    · exact v₃_mem_T

lemma isCompact_T : IsCompact T := by
  rw [T_eq_convexHull]
  have hfin : ({v₁, v₂, v₃} : Set E3).Finite :=
    ((Set.finite_singleton v₃).insert v₂).insert v₁
  exact hfin.isCompact_convexHull ℝ

lemma isCompact_V_top : IsCompact V_top := by
  have hfin : V_top.Finite :=
    ((Set.finite_singleton (v₃ + ε • e₃)).insert (v₂ + ε • e₃)).insert (v₁ + ε • e₃)
  exact hfin.isCompact

theorem isCompact_A₀ : IsCompact A₀ :=
  isCompact_T.union isCompact_V_top

theorem nonempty_A₀ : A₀.Nonempty :=
  ⟨v₁, Or.inl v₁_mem_T⟩

/-! ## Upper Bound on `convexityDefect A₀` -/

/-- The triangular prism `T + [0, ε] e₃` containing `A₀` and hence `conv(A₀)`. -/
def Prism : Set E3 :=
  {z | ∃ t ∈ T, ∃ s : ℝ, 0 ≤ s ∧ s ≤ ε ∧ z = t + s • e₃}

lemma convex_Prism : Convex ℝ Prism := by
  rintro x ⟨t₁, ht₁, s₁, hs₁0, hs₁ε, rfl⟩
  rintro y ⟨t₂, ht₂, s₂, hs₂0, hs₂ε, rfl⟩
  intro a b ha hb hab
  refine ⟨a • t₁ + b • t₂, convex_T ht₁ ht₂ ha hb hab, a * s₁ + b * s₂,
    by positivity, by nlinarith, ?_⟩
  apply ext_pt3 <;> simp <;> ring

lemma A₀_subset_Prism : A₀ ⊆ Prism := by
  rintro x (hxT | hxV)
  · refine ⟨x, hxT, 0, le_rfl, by norm_num [ε], by simp⟩
  · rcases hxV with rfl | rfl | rfl
    · exact ⟨v₁, v₁_mem_T, ε, by norm_num [ε], le_rfl, rfl⟩
    · exact ⟨v₂, v₂_mem_T, ε, by norm_num [ε], le_rfl, rfl⟩
    · exact ⟨v₃, v₃_mem_T, ε, by norm_num [ε], le_rfl, rfl⟩

lemma convexHull_A₀_subset_Prism : convexHull ℝ A₀ ⊆ Prism :=
  convexHull_min A₀_subset_Prism convex_Prism

theorem convexityDefect_A₀_le : DynFarkhiSpec.convexityDefect A₀ ≤ 1 / 10 := by
  unfold DynFarkhiSpec.convexityDefect
  refine Metric.hausdorffDist_le_of_mem_dist (by norm_num) ?_ ?_
  · intro x hx
    exact ⟨x, subset_convexHull ℝ A₀ hx, by simp⟩
  · intro y hy
    rcases convexHull_A₀_subset_Prism hy with ⟨t, ht, s, hs0, hsε, rfl⟩
    refine ⟨t, Or.inl ht, ?_⟩
    have hsq : dist (t + s • e₃) t ^ 2 = s ^ 2 := by
      rw [dist_sq_eq3]
      simp [e₃]
    have hd_nn : 0 ≤ dist (t + s • e₃) t := dist_nonneg
    rw [show ε = 1 / 10 from rfl] at hsε
    nlinarith [sq_nonneg (dist (t + s • e₃) t - s)]

/-! ## Lower Bound on `convexityDefect (A₀ + A₀)` -/

/-- Horizontal norm-squared identity for linear combinations of the centered equilateral vertices
`v₁, v₂, v₃`: the horizontal squared length equals the symmetric quadratic form
`c₁² + c₂² + c₃² - c₁ c₂ - c₂ c₃ - c₃ c₁`. -/
lemma horiz_sq_eq_quad (c₁ c₂ c₃ : ℝ) :
    (c₁ • v₁ + c₂ • v₂ + c₃ • v₃).ofLp 0 ^ 2 +
      (c₁ • v₁ + c₂ • v₂ + c₃ • v₃).ofLp 1 ^ 2 =
      c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2 - c₁ * c₂ - c₂ * c₃ - c₃ * c₁ := by
  have hw0 : (c₁ • v₁ + c₂ • v₂ + c₃ • v₃).ofLp 0 = c₁ - (1 / 2) * c₂ - (1 / 2) * c₃ := by
    simp only [v₁, v₂, v₃, ofLp_add3, ofLp_smul3, pt3_0]; ring
  have hw1 : (c₁ • v₁ + c₂ • v₂ + c₃ • v₃).ofLp 1 = (Real.sqrt 3 / 2) * (c₂ - c₃) := by
    simp only [v₁, v₂, v₃, ofLp_add3, ofLp_smul3, pt3_1]; ring
  rw [hw0, hw1]
  linear_combination (1 / 4) * (c₂ - c₃) ^ 2 * sq_sqrt_three

lemma mem_T_ofLp_two {t : E3} (ht : t ∈ T) : t.ofLp 2 = 0 := by
  rcases ht with ⟨l₁, l₂, l₃, -, -, -, -, rfl⟩
  simp [v₁, v₂, v₃]

lemma pStar_mem_convexHull_sum :
    pStar ∈ convexHull ℝ (Set.image2 (· + ·) A₀ A₀) := by
  let S : Set E3 := Set.image2 (· + ·) A₀ A₀
  let u₁ : E3 := (v₁ + ε • e₃) + (v₁ + ε • e₃)
  let u₂ : E3 := (v₂ + ε • e₃) + (v₂ + ε • e₃)
  let u₃ : E3 := (v₃ + ε • e₃) + (v₃ + ε • e₃)
  have hu₁ : u₁ ∈ convexHull ℝ S :=
    subset_convexHull ℝ S ⟨v₁ + ε • e₃, Or.inr (Or.inl rfl), v₁ + ε • e₃, Or.inr (Or.inl rfl), rfl⟩
  have hu₂ : u₂ ∈ convexHull ℝ S :=
    subset_convexHull ℝ S ⟨v₂ + ε • e₃, Or.inr (Or.inr (Or.inl rfl)),
      v₂ + ε • e₃, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
  have hu₃ : u₃ ∈ convexHull ℝ S :=
    subset_convexHull ℝ S ⟨v₃ + ε • e₃, Or.inr (Or.inr (Or.inr rfl)),
      v₃ + ε • e₃, Or.inr (Or.inr (Or.inr rfl)), rfl⟩
  let w : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]
  let z : Fin 3 → E3 := ![u₁, u₂, u₃]
  have hw0 : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := by
    intro i _; fin_cases i <;> norm_num [w]
  have hw1 : ∑ i ∈ (Finset.univ : Finset (Fin 3)), w i = 1 := by
    simp [w, Fin.sum_univ_three]; norm_num
  have hz : ∀ i ∈ (Finset.univ : Finset (Fin 3)), z i ∈ convexHull ℝ S := by
    intro i _; fin_cases i <;> simp [z, hu₁, hu₂, hu₃]
  have hcomb := (convex_convexHull ℝ S).sum_mem hw0 hw1 hz
  have heq : ∑ i ∈ (Finset.univ : Finset (Fin 3)), w i • z i = pStar := by
    apply ext_pt3
    · simp [w, z, u₁, u₂, u₃, pStar, v₁, v₂, v₃, e₃, Fin.sum_univ_three]; ring
    · simp [w, z, u₁, u₂, u₃, pStar, v₁, v₂, v₃, e₃, Fin.sum_univ_three]
    · simp [w, z, u₁, u₂, u₃, pStar, v₁, v₂, v₃, e₃, Fin.sum_univ_three]; ring
  rw [← heq]
  exact hcomb

lemma dist_pStar_vertex_add_T_sq {v t : E3} (hv : v ∈ V_top) (ht : t ∈ T) :
    (1 / 25 : ℝ) ≤ dist pStar (v + t) ^ 2 := by
  rcases ht with ⟨l₁, l₂, l₃, hl₁, hl₂, hl₃, hsum, rfl⟩
  rcases hv with rfl | rfl | rfl
  · let w : E3 := (1 + l₁) • v₁ + l₂ • v₂ + l₃ • v₃
    have hxy : ((v₁ + ε • e₃) + (l₁ • v₁ + l₂ • v₂ + l₃ • v₃)).ofLp 0 = w.ofLp 0 ∧
        ((v₁ + ε • e₃) + (l₁ • v₁ + l₂ • v₂ + l₃ • v₃)).ofLp 1 = w.ofLp 1 := by
      constructor
      · simp only [w, e₃, ofLp_add3, ofLp_smul3, pt3_0]; ring
      · simp only [w, e₃, ofLp_add3, ofLp_smul3, pt3_1]; ring
    have hquad := horiz_sq_eq_quad (1 + l₁) l₂ l₃
    have hrew : (1 + l₁) ^ 2 + l₂ ^ 2 + l₃ ^ 2 - (1 + l₁) * l₂ - l₂ * l₃ - l₃ * (1 + l₁) =
        (1 / 4) * (2 * (1 + l₁) - l₂ - l₃) ^ 2 + (3 / 4) * (l₂ - l₃) ^ 2 := by ring
    rw [dist_sq_eq3]
    simp only [pStar, pt3_0, pt3_1, zero_sub, neg_sq, hxy.1, hxy.2]
    nlinarith [hquad, hrew, sq_nonneg (l₂ - l₃), sq_nonneg (pStar.ofLp 2 - ((v₁ + ε • e₃) + (l₁ • v₁ + l₂ • v₂ + l₃ • v₃)).ofLp 2)]
  · let w : E3 := l₁ • v₁ + (1 + l₂) • v₂ + l₃ • v₃
    have hxy : ((v₂ + ε • e₃) + (l₁ • v₁ + l₂ • v₂ + l₃ • v₃)).ofLp 0 = w.ofLp 0 ∧
        ((v₂ + ε • e₃) + (l₁ • v₁ + l₂ • v₂ + l₃ • v₃)).ofLp 1 = w.ofLp 1 := by
      constructor
      · simp only [w, e₃, ofLp_add3, ofLp_smul3, pt3_0]; ring
      · simp only [w, e₃, ofLp_add3, ofLp_smul3, pt3_1]; ring
    have hquad := horiz_sq_eq_quad l₁ (1 + l₂) l₃
    have hrew : l₁ ^ 2 + (1 + l₂) ^ 2 + l₃ ^ 2 - l₁ * (1 + l₂) - (1 + l₂) * l₃ - l₃ * l₁ =
        (1 / 4) * (2 * (1 + l₂) - l₃ - l₁) ^ 2 + (3 / 4) * (l₃ - l₁) ^ 2 := by ring
    rw [dist_sq_eq3]
    simp only [pStar, pt3_0, pt3_1, zero_sub, neg_sq, hxy.1, hxy.2]
    nlinarith [hquad, hrew, sq_nonneg (l₃ - l₁), sq_nonneg (pStar.ofLp 2 - ((v₂ + ε • e₃) + (l₁ • v₁ + l₂ • v₂ + l₃ • v₃)).ofLp 2)]
  · let w : E3 := l₁ • v₁ + l₂ • v₂ + (1 + l₃) • v₃
    have hxy : ((v₃ + ε • e₃) + (l₁ • v₁ + l₂ • v₂ + l₃ • v₃)).ofLp 0 = w.ofLp 0 ∧
        ((v₃ + ε • e₃) + (l₁ • v₁ + l₂ • v₂ + l₃ • v₃)).ofLp 1 = w.ofLp 1 := by
      constructor
      · simp only [w, e₃, ofLp_add3, ofLp_smul3, pt3_0]; ring
      · simp only [w, e₃, ofLp_add3, ofLp_smul3, pt3_1]; ring
    have hquad := horiz_sq_eq_quad l₁ l₂ (1 + l₃)
    have hrew : l₁ ^ 2 + l₂ ^ 2 + (1 + l₃) ^ 2 - l₁ * l₂ - l₂ * (1 + l₃) - (1 + l₃) * l₁ =
        (1 / 4) * (2 * (1 + l₃) - l₁ - l₂) ^ 2 + (3 / 4) * (l₁ - l₂) ^ 2 := by ring
    rw [dist_sq_eq3]
    simp only [pStar, pt3_0, pt3_1, zero_sub, neg_sq, hxy.1, hxy.2]
    nlinarith [hquad, hrew, sq_nonneg (l₁ - l₂), sq_nonneg (pStar.ofLp 2 - ((v₃ + ε • e₃) + (l₁ • v₁ + l₂ • v₂ + l₃ • v₃)).ofLp 2)]

lemma dist_pStar_two_vertices_sq {u v : E3} (hu : u ∈ V_top) (hv : v ∈ V_top) :
    (1 / 25 : ℝ) ≤ dist pStar (u + v) ^ 2 := by
  rw [dist_sq_eq3]
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    (simp only [pStar, v₁, v₂, v₃, e₃, ofLp_add3, ofLp_smul3, pt3_0, pt3_1, pt3_2]
     nlinarith [sq_sqrt_three])

lemma dist_pStar_sum_ge {z : E3} (hz : z ∈ Set.image2 (· + ·) A₀ A₀) :
    (1 / 5 : ℝ) ≤ dist pStar z := by
  suffices hsq : (1 / 25 : ℝ) ≤ dist pStar z ^ 2 by
    have hd : 0 ≤ dist pStar z := dist_nonneg
    nlinarith [sq_nonneg (dist pStar z - 1 / 5)]
  rcases hz with ⟨a₁, ha₁, a₂, ha₂, rfl⟩
  rcases ha₁ with h1T | h1V <;> rcases ha₂ with h2T | h2V
  · rw [dist_sq_eq3]
    have hz1 := mem_T_ofLp_two h1T
    have hz2 := mem_T_ofLp_two h2T
    have hzsum : (a₁ + a₂).ofLp 2 = 0 := by simp [hz1, hz2]
    rw [hzsum]
    have hp2 : pStar.ofLp 2 = 1 / 5 := by simp [pStar, ε]; norm_num
    rw [hp2]
    nlinarith [sq_nonneg (pStar.ofLp 0 - (a₁ + a₂).ofLp 0),
               sq_nonneg (pStar.ofLp 1 - (a₁ + a₂).ofLp 1)]
  · change (1 / 25 : ℝ) ≤ dist pStar (a₁ + a₂) ^ 2
    rw [add_comm]
    exact dist_pStar_vertex_add_T_sq h2V h1T
  · exact dist_pStar_vertex_add_T_sq h1V h2T
  · exact dist_pStar_two_vertices_sq h1V h2V

theorem one_fifth_le_convexityDefect_sum :
    (1 / 5 : ℝ) ≤ DynFarkhiSpec.convexityDefect (Set.image2 (· + ·) A₀ A₀) := by
  let S : Set E3 := Set.image2 (· + ·) A₀ A₀
  have hS_eq : S = (fun p : E3 × E3 => p.1 + p.2) '' (A₀ ×ˢ A₀) := by
    ext z
    simp [S]
  have hS_compact : IsCompact S := by
    rw [hS_eq]
    exact (isCompact_A₀.prod isCompact_A₀).image continuous_add
  have hS_nonempty : S.Nonempty :=
    ⟨v₁ + v₁, v₁, Or.inl v₁_mem_T, v₁, Or.inl v₁_mem_T, rfl⟩
  have hconv_nonempty : (convexHull ℝ S).Nonempty :=
    hS_nonempty.mono (subset_convexHull ℝ S)
  have hS_bdd : Bornology.IsBounded S := hS_compact.isBounded
  have hconv_bdd : Bornology.IsBounded (convexHull ℝ S) :=
    isBounded_convexHull.mpr hS_bdd
  have hfin : Metric.hausdorffEDist (convexHull ℝ S) S ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
      hconv_nonempty hS_nonempty hconv_bdd hS_bdd
  have hinf_le : Metric.infDist pStar S ≤ DynFarkhiSpec.convexityDefect S := by
    unfold DynFarkhiSpec.convexityDefect
    rw [Metric.hausdorffDist_comm]
    exact Metric.infDist_le_hausdorffDist_of_mem pStar_mem_convexHull_sum hfin
  have hle_inf : (1 / 5 : ℝ) ≤ Metric.infDist pStar S :=
    (Metric.le_infDist hS_nonempty).mpr (fun _ hz => dist_pStar_sum_ge hz)
  exact hle_inf.trans hinf_le

/-- **Symmetric (`A = B`) Disproof in `ℝ³`**:
`convexityDefect(A₀)^2 + convexityDefect(A₀)^2 < convexityDefect(A₀ + A₀)^2`. -/
theorem symmetric_dyn_farkhi_counterexample_dim3 :
    DynFarkhiSpec.convexityDefect A₀ ^ 2 + DynFarkhiSpec.convexityDefect A₀ ^ 2 <
      DynFarkhiSpec.convexityDefect (Set.image2 (· + ·) A₀ A₀) ^ 2 := by
  have hd_nn : 0 ≤ DynFarkhiSpec.convexityDefect A₀ := Metric.hausdorffDist_nonneg
  have hd_le : DynFarkhiSpec.convexityDefect A₀ ≤ 1 / 10 := convexityDefect_A₀_le
  have hsum_ge : (1 / 5 : ℝ) ≤ DynFarkhiSpec.convexityDefect (Set.image2 (· + ·) A₀ A₀) :=
    one_fifth_le_convexityDefect_sum
  nlinarith

/-- **Disproof of the Dyn–Farkhi Conjecture (`DynFarkhiSpec.Target`)**. -/
theorem dyn_farkhi_disproved : DynFarkhiSpec.Target := by
  intro hConj
  have h3 := hConj 3 (by norm_num) A₀ A₀ nonempty_A₀ isCompact_A₀ nonempty_A₀ isCompact_A₀
  linarith [symmetric_dyn_farkhi_counterexample_dim3]

end DynFarkhi
