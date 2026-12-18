-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.KSW.KSWGridAPI

/-! # KSW node data

For `P` analytic on the torus chart, nonnegative on the unit torus, vanishing exactly at finitely
many `positiveNode`s: periodicity of `P ∘ torusChart`, the quadratic lower bound near each node,
a positive lower bound away from all nodes, global derivative bounds, quadratic upper bounds at
nodes, and local integrability of `log (P ∘ torusChart)`. -/

@[expose] public section

namespace TiltedIsing.KSWDraft

open Filter MeasureTheory Asymptotics Metric Set
open scoped Classical Topology ContDiff

noncomputable section

/-! ### Phases and the torus chart -/

theorem ksw_phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem ksw_phase_eq_iff {x y : ℝ} : phase x = phase y ↔ ∃ n : ℤ, x = y + n := by
  unfold phase
  rw [Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    have : ((x : ℂ)) = (y : ℂ) + n := by
      apply mul_left_cancel₀ h2
      linear_combination hn
    exact_mod_cast this
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [hn]
    push_cast
    ring

theorem ksw_norm_phase (x : ℝ) : ‖phase x‖ = 1 := by
  unfold phase
  rw [Complex.norm_exp]
  simp

theorem ksw_phase_phaseCoord {z : ℂ} (hz : ‖z‖ = 1) : phase (phaseCoord z) = z := by
  unfold phase phaseCoord
  have h2 : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have : (2 * (Real.pi : ℂ) * Complex.I * ((Complex.arg z / (2 * Real.pi) : ℝ) : ℂ))
      = (Complex.arg z : ℂ) * Complex.I := by
    push_cast
    field_simp
  rw [this]
  have := Complex.norm_mul_exp_arg_mul_I z
  rwa [hz, Complex.ofReal_one, one_mul] at this

theorem ksw_torusChart_unit (x : I2 → ℝ) : unitTorus (torusChart x) :=
  ⟨ksw_norm_phase _, ksw_norm_phase _⟩

/-- The integer translation of a point of `I2 → ℝ`. -/
def kswLat (k : I2 → ℤ) : I2 → ℝ := fun i => (k i : ℝ)

theorem ksw_torusChart_add_lat (x : I2 → ℝ) (k : I2 → ℤ) :
    torusChart (x + kswLat k) = torusChart x := by
  unfold torusChart kswLat
  simp only [Pi.add_apply]
  rw [Prod.ext_iff]
  constructor
  · exact ksw_phase_eq_iff.2 ⟨k 0, rfl⟩
  · exact ksw_phase_eq_iff.2 ⟨k 1, rfl⟩

theorem ksw_torusChart_eq_iff {x y : I2 → ℝ} :
    torusChart x = torusChart y ↔ ∃ k : I2 → ℤ, x = y + kswLat k := by
  constructor
  · intro h
    unfold torusChart at h
    rw [Prod.ext_iff] at h
    obtain ⟨n0, h0⟩ := ksw_phase_eq_iff.1 h.1
    obtain ⟨n1, h1⟩ := ksw_phase_eq_iff.1 h.2
    refine ⟨![n0, n1], ?_⟩
    ext i
    fin_cases i
    · simpa [kswLat] using h0
    · simpa [kswLat] using h1
  · rintro ⟨k, rfl⟩
    exact ksw_torusChart_add_lat y k

/-- Chart coordinates of a point of the unit torus. -/
def kswNodeCoord (p : TorusPoint) : I2 → ℝ := ![phaseCoord p.1, phaseCoord p.2]

theorem ksw_torusChart_nodeCoord {p : TorusPoint} (hp : unitTorus p) :
    torusChart (kswNodeCoord p) = p := by
  unfold torusChart kswNodeCoord
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [ksw_phase_phaseCoord hp.1, ksw_phase_phaseCoord hp.2]

/-! ### Near-node lower bound -/

theorem ksw_norm_sq_le (x : I2 → ℝ) : ‖x‖ ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 := by
  have h : ‖x‖ ≤ Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    rw [Real.norm_eq_abs]
    apply Real.abs_le_sqrt
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  calc ‖x‖ ^ 2 ≤ Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ^ 2 := by gcongr
    _ = _ := Real.sq_sqrt (by positivity)

theorem ksw_quadratic_apply (H : Hessian) (x : I2 → ℝ) :
    quadratic H x = H 0 0 * x 0 ^ 2 + (H 0 1 + H 1 0) * x 0 * x 1 + H 1 1 * x 1 ^ 2 := by
  simp [quadratic, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  ring

theorem ksw_quadratic_lower {H : Hessian} (h01 : H 0 1 = H 1 0) (h0 : 0 < H 0 0)
    (h1 : 0 < H 1 1) (hd : 0 < H.det) :
    ∃ l : ℝ, 0 < l ∧ ∀ x : I2 → ℝ, l * ‖x‖ ^ 2 ≤ quadratic H x := by
  rw [Matrix.det_fin_two] at hd
  refine ⟨(H 0 0 * H 1 1 - H 0 1 * H 1 0) / (H 0 0 + H 1 1), by positivity, fun x => ?_⟩
  rw [ksw_quadratic_apply]
  have hs : 0 < H 0 0 + H 1 1 := by positivity
  have hx := ksw_norm_sq_le x
  have hl : 0 ≤ (H 0 0 * H 1 1 - H 0 1 * H 1 0) / (H 0 0 + H 1 1) := by positivity
  calc (H 0 0 * H 1 1 - H 0 1 * H 1 0) / (H 0 0 + H 1 1) * ‖x‖ ^ 2
      ≤ (H 0 0 * H 1 1 - H 0 1 * H 1 0) / (H 0 0 + H 1 1) * (x 0 ^ 2 + x 1 ^ 2) := by gcongr
    _ ≤ _ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hs]
      have := h01
      rw [← h01]
      nlinarith [sq_nonneg (H 0 0 * x 0 + H 0 1 * x 1), sq_nonneg (H 0 1 * x 0 + H 1 1 * x 1)]

theorem ksw_node_apply {P : TorusPoint → ℝ} {p : TorusPoint} (hp : unitTorus p) (x : I2 → ℝ) :
    P (p.1 * phase (x 0 / 2), p.2 * phase (x 1 / 2)) =
      P (torusChart (kswNodeCoord p + (1 / 2 : ℝ) • x)) := by
  congr 1
  have := ksw_torusChart_nodeCoord hp
  unfold torusChart kswNodeCoord at this ⊢
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [ksw_phase_add, ksw_phase_add, ksw_phase_phaseCoord hp.1, ksw_phase_phaseCoord hp.2]
  congr 3 <;> ring_nf

/-- Quadratic lower bound near a positive node, in chart coordinates centered at the node. -/
theorem ksw_near_lower {P : TorusPoint → ℝ} {p : TorusPoint} {H : Hessian}
    (hn : positiveNode P p H) :
    ∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ y : I2 → ℝ, ‖y‖ ≤ δ →
      c * ‖y‖ ^ 2 ≤ P (torusChart (kswNodeCoord p + y)) := by
  obtain ⟨hu, -, h01, h0, h1, hd, hO⟩ := hn
  obtain ⟨l, hl, hQ⟩ := ksw_quadratic_lower h01 h0 h1 hd
  obtain ⟨C, hC, hb⟩ := hO.exists_pos
  have hb' := hb.bound
  rw [Metric.eventually_nhds_iff] at hb'
  obtain ⟨ε, hε, hεb⟩ := hb'
  have hpi : 0 < Real.pi ^ 2 := by positivity
  refine ⟨2 * Real.pi ^ 2 * l, by positivity,
    min (ε / 4) (Real.pi ^ 2 * l / (4 * C)), by positivity, fun y hy => ?_⟩
  have hy1 : ‖y‖ ≤ ε / 4 := hy.trans (min_le_left _ _)
  have hy2 : ‖y‖ ≤ Real.pi ^ 2 * l / (4 * C) := hy.trans (min_le_right _ _)
  set x : I2 → ℝ := (2 : ℝ) • y with hx
  have hxn : ‖x‖ = 2 * ‖y‖ := by
    rw [hx, norm_smul]; simp
  have hxy : (1 / 2 : ℝ) • x = y := by
    rw [hx, smul_smul]; norm_num
  have hdist : dist x 0 < ε := by
    rw [dist_zero_right, hxn]; linarith
  have h := hεb hdist
  rw [ksw_node_apply (P := P) hu x, hxy] at h
  have hCx : C * ‖x‖ ≤ Real.pi ^ 2 * l / 2 := by
    rw [hxn]
    have : C * ‖y‖ ≤ Real.pi ^ 2 * l / 4 := by
      calc C * ‖y‖ ≤ C * (Real.pi ^ 2 * l / (4 * C)) := by gcongr
        _ = _ := by field_simp
    linarith
  have hq := hQ x
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le] at h
  have hn3 : |‖x‖ ^ 3| = ‖x‖ ^ 3 := abs_of_nonneg (by positivity)
  rw [hn3] at h
  have hxs : ‖x‖ ^ 2 = 4 * ‖y‖ ^ 2 := by rw [hxn]; ring
  have h3 : C * ‖x‖ ^ 3 ≤ Real.pi ^ 2 * l / 2 * ‖x‖ ^ 2 := by
    calc C * ‖x‖ ^ 3 = (C * ‖x‖) * ‖x‖ ^ 2 := by ring
      _ ≤ _ := by gcongr
  have hq2 : Real.pi ^ 2 * (l * ‖x‖ ^ 2) ≤ Real.pi ^ 2 * quadratic H x := by gcongr
  rw [hxs] at h3 hq2
  nlinarith [h.1, h.2]

/-! ### Lattice reduction and the lower bound away from nodes -/

theorem ksw_lat_add (k m : I2 → ℤ) : kswLat (k + m) = kswLat k + kswLat m := by
  ext i; simp [kswLat]

theorem ksw_floor_reduce (x : I2 → ℝ) :
    ∃ k : I2 → ℤ, x + kswLat k ∈ Icc (0 : I2 → ℝ) 1 := by
  refine ⟨fun i => -⌊x i⌋, ?_⟩
  constructor
  · intro i
    simp only [Pi.add_apply, kswLat, Pi.zero_apply]
    push_cast
    linarith [Int.floor_le (x i)]
  · intro i
    simp only [Pi.add_apply, kswLat, Pi.one_apply]
    push_cast
    linarith [Int.lt_floor_add_one (x i)]

theorem ksw_away_lower {ι : Type*} {F : (I2 → ℝ) → ℝ} (hc : Continuous F)
    (hper : ∀ x k, F (x + kswLat k) = F x) (hnn : ∀ x, 0 ≤ F x)
    (a : ι → I2 → ℝ) (hz : ∀ x, F x = 0 → ∃ j k, x = a j + kswLat k) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, (∀ j k, δ ≤ ‖x - (a j + kswLat k)‖) → c ≤ F x := by
  set S : Set (I2 → ℝ) :=
    Icc (0 : I2 → ℝ) 1 ∩ ⋂ j, ⋂ k, {y | δ ≤ ‖y - (a j + kswLat k)‖} with hS
  have hSc : IsCompact S := by
    refine isCompact_Icc.of_isClosed_subset ?_ inter_subset_left
    refine isClosed_Icc.inter (isClosed_iInter fun j => isClosed_iInter fun k => ?_)
    exact isClosed_le continuous_const (by fun_prop)
  have hred : ∀ x, (∀ j k, δ ≤ ‖x - (a j + kswLat k)‖) →
      ∃ y ∈ S, F x = F y := by
    intro x hx
    obtain ⟨m, hm⟩ := ksw_floor_reduce x
    refine ⟨x + kswLat m, ⟨hm, ?_⟩, (hper x m).symm⟩
    simp only [mem_iInter, mem_setOf_eq]
    intro j k
    have : x + kswLat m - (a j + kswLat k) = x - (a j + kswLat (k - m)) := by
      ext i; simp [kswLat]; ring
    rw [this]; exact hx j (k - m)
  by_cases hne : S.Nonempty
  · obtain ⟨y0, hy0, hmin⟩ := hSc.exists_isMinOn hne hc.continuousOn
    have hpos : 0 < F y0 := by
      rcases (hnn y0).lt_or_eq with h | h
      · exact h
      · exfalso
        obtain ⟨j, k, hjk⟩ := hz y0 h.symm
        have := (mem_iInter.1 (mem_iInter.1 hy0.2 j) k)
        simp only [mem_setOf_eq] at this
        rw [hjk, sub_self, norm_zero] at this
        linarith
    refine ⟨F y0, hpos, fun x hx => ?_⟩
    obtain ⟨y, hy, hxy⟩ := hred x hx
    rw [hxy]
    exact hmin hy
  · refine ⟨1, one_pos, fun x hx => ?_⟩
    obtain ⟨y, hy, -⟩ := hred x hx
    exact absurd ⟨y, hy⟩ hne

/-! ### Global derivative bounds -/

theorem ksw_periodic_bdd {E : Type*} [NormedAddCommGroup E] {G : (I2 → ℝ) → E}
    (hc : Continuous G) (hper : ∀ x k, G (x + kswLat k) = G x) : ∃ B : ℝ, ∀ x, ‖G x‖ ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : I2 → ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨B, fun x => ?_⟩
  obtain ⟨k, hk⟩ := ksw_floor_reduce x
  rw [← hper x k]
  exact hB _ hk

theorem ksw_fderiv_periodic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : (I2 → ℝ) → E} (hper : ∀ x k, G (x + kswLat k) = G x) :
    ∀ x k, fderiv ℝ G (x + kswLat k) = fderiv ℝ G x := by
  intro x k
  have h : (fun z => G (z + kswLat k)) = G := funext fun z => hper z k
  have := fderiv_comp_add_right (𝕜 := ℝ) (f := G) (x := x) (kswLat k)
  rw [h] at this
  exact this.symm

theorem ksw_iteratedFDeriv_periodic {F : (I2 → ℝ) → ℝ}
    (hper : ∀ x k, F (x + kswLat k) = F x) (n : ℕ) :
    ∀ x k, iteratedFDeriv ℝ n F (x + kswLat k) = iteratedFDeriv ℝ n F x := by
  intro x k
  have h : (fun z => F (z + kswLat k)) = F := funext fun z => hper z k
  have := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := F) n (kswLat k) x
  rw [h] at this
  exact this.symm

/-- All iterated derivatives of a smooth periodic function are bounded. -/
theorem ksw_iteratedFDeriv_bdd {F : (I2 → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F)
    (hper : ∀ x k, F (x + kswLat k) = F x) (n : ℕ) :
    ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ n F x‖ ≤ B :=
  ksw_periodic_bdd (hF.continuous_iteratedFDeriv (by exact_mod_cast le_top))
    (ksw_iteratedFDeriv_periodic hper n)

/-- Bounds for `F`, `fderiv F`, `fderiv (fderiv F)`. -/
theorem ksw_deriv_bdd {F : (I2 → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F)
    (hper : ∀ x k, F (x + kswLat k) = F x) :
    ∃ B0 B1 B2 : ℝ, (∀ x, ‖F x‖ ≤ B0) ∧ (∀ x, ‖fderiv ℝ F x‖ ≤ B1) ∧
      (∀ x, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ B2) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (by simp)
  obtain ⟨B0, h0⟩ := ksw_periodic_bdd hF.continuous hper
  obtain ⟨B1, h1'⟩ := ksw_periodic_bdd (hF.continuous_fderiv (by simp)) (ksw_fderiv_periodic hper)
  obtain ⟨B2, h2⟩ := ksw_periodic_bdd (h1.continuous_fderiv (by simp))
    (ksw_fderiv_periodic (ksw_fderiv_periodic hper))
  exact ⟨B0, B1, B2, h0, h1', h2⟩

/-- Quadratic upper bounds at a zero of a smooth nonnegative function. -/
theorem ksw_node_upper {F : (I2 → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F) (hnn : ∀ x, 0 ≤ F x)
    {q : I2 → ℝ} (hq : F q = 0) {B2 : ℝ}
    (hB : ∀ z, ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ B2) (y : I2 → ℝ) :
    ‖fderiv ℝ F (q + y)‖ ≤ B2 * ‖y‖ ∧ |F (q + y)| ≤ B2 * ‖y‖ ^ 2 := by
  have hmin : IsLocalMin F q := Filter.Eventually.of_forall fun x => by rw [hq]; exact hnn x
  have h0 : fderiv ℝ F q = 0 := hmin.fderiv_eq_zero
  have h1 : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (by simp)
  have hd1 : ∀ z, DifferentiableAt ℝ (fderiv ℝ F) z := fun z =>
    (h1.differentiable (by simp)) z
  have hfirst : ∀ w : I2 → ℝ, ‖fderiv ℝ F (q + w)‖ ≤ B2 * ‖w‖ := by
    intro w
    have := Convex.norm_image_sub_le_of_norm_fderiv_le (f := fderiv ℝ F) (s := univ) (C := B2)
      (fun z _ => hd1 z) (fun z _ => hB z) convex_univ (mem_univ q) (mem_univ (q + w))
    simpa [h0] using this
  refine ⟨hfirst y, ?_⟩
  have hd0 : ∀ z, DifferentiableAt ℝ F z := fun z => (hF.differentiable (by simp)) z
  have hB2 : 0 ≤ B2 := (norm_nonneg _).trans (hB 0)
  have hbd : ∀ z ∈ closedBall q ‖y‖, ‖fderiv ℝ F z‖ ≤ B2 * ‖y‖ := by
    intro z hz
    have hz' : ‖z - q‖ ≤ ‖y‖ := by simpa [dist_eq_norm] using hz
    have h := hfirst (z - q)
    rw [add_sub_cancel] at h
    exact h.trans (by gcongr)
  have := Convex.norm_image_sub_le_of_norm_fderiv_le (f := F) (s := closedBall q ‖y‖)
    (C := B2 * ‖y‖) (x := q) (y := q + y) (fun z _ => hd0 z) hbd (convex_closedBall _ _)
    (mem_closedBall_self (norm_nonneg y)) (by simp [dist_eq_norm])
  rw [hq, sub_zero, add_sub_cancel_left, Real.norm_eq_abs] at this
  calc |F (q + y)| ≤ B2 * ‖y‖ * ‖y‖ := this
    _ = _ := by ring

/-! ### Integrability of the logarithm -/

theorem ksw_abs_log_le_inv {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) : |Real.log t| ≤ t⁻¹ := by
  have hl : Real.log t ≤ 0 := Real.log_nonpos h0.le h1
  rw [abs_of_nonpos hl, ← Real.log_inv]
  have := Real.log_le_sub_one_of_pos (inv_pos.2 h0)
  linarith

theorem ksw_log_integrableOn_ball {F : (I2 → ℝ) → ℝ} (hc : Continuous F) {B0 : ℝ}
    (hB0 : ∀ x, F x ≤ B0) {x : I2 → ℝ} (hx0 : F x = 0) {c δ : ℝ} (hcpos : 0 < c)
    (hδ : 0 < δ) (hlow : ∀ y : I2 → ℝ, ‖y‖ ≤ δ → c * ‖y‖ ^ 2 ≤ F (x + y)) :
    ∃ r : ℝ, 0 < r ∧ IntegrableOn (fun z => Real.log (F z)) (ball x r) := by
  set r : ℝ := min δ 1 with hr
  have hrpos : 0 < r := lt_min hδ one_pos
  refine ⟨r, hrpos, ?_⟩
  set Bm : ℝ := max B0 1 with hBm
  set L : ℝ := |Real.log c| + |Real.log Bm| with hL
  have key : ∀ y ∈ ball (0 : I2 → ℝ) r,
      ‖Real.log (F (x + y))‖ ≤ (L + 2) * ‖y‖ ^ (-(1 : ℝ)) := by
    intro y hy
    have hyr : ‖y‖ < r := by simpa using hy
    by_cases hy0 : y = 0
    · subst hy0
      simp [hx0]
    have hyp : 0 < ‖y‖ := norm_pos_iff.2 hy0
    have hy1 : ‖y‖ ≤ 1 := (hyr.trans_le (min_le_right _ _)).le
    have hyδ : ‖y‖ ≤ δ := (hyr.trans_le (min_le_left _ _)).le
    have hlow' := hlow y hyδ
    have hFpos : 0 < F (x + y) := lt_of_lt_of_le (by positivity) hlow'
    have hup : Real.log (F (x + y)) ≤ |Real.log Bm| := by
      calc Real.log (F (x + y)) ≤ Real.log Bm :=
            Real.log_le_log hFpos ((hB0 _).trans (le_max_left _ _))
        _ ≤ _ := le_abs_self _
    have hlo : -(|Real.log c| + 2 * |Real.log ‖y‖|) ≤ Real.log (F (x + y)) := by
      have h1 : Real.log (c * ‖y‖ ^ 2) ≤ Real.log (F (x + y)) :=
        Real.log_le_log (by positivity) hlow'
      rw [Real.log_mul hcpos.ne' (by positivity), Real.log_pow] at h1
      have := neg_abs_le (Real.log c)
      have := neg_abs_le (Real.log ‖y‖)
      push_cast at h1
      linarith
    have habs : |Real.log (F (x + y))| ≤ |Real.log c| + |Real.log Bm| + 2 * |Real.log ‖y‖| := by
      rw [abs_le]
      constructor
      · linarith [abs_nonneg (Real.log Bm)]
      · linarith [abs_nonneg (Real.log c), abs_nonneg (Real.log ‖y‖)]
    have hinv : 1 ≤ ‖y‖⁻¹ := (one_le_inv₀ hyp).2 hy1
    have hlg := ksw_abs_log_le_inv hyp hy1
    rw [Real.rpow_neg_one, Real.norm_eq_abs]
    have hL0 : 0 ≤ L := by positivity
    nlinarith [abs_nonneg (Real.log ‖y‖)]
  have hfin : Module.finrank ℝ (I2 → ℝ) = 2 := by simp [I2]
  have hmeas : AEStronglyMeasurable (fun y => Real.log (F (x + y))) volume :=
    (Real.measurable_log.comp (hc.measurable.comp (measurable_const_add x))).aestronglyMeasurable
  have h1 := integrableOn_ball_of_norm_le_rpow (μ := volume) (E := I2 → ℝ)
    (by rw [hfin]; norm_num) (f := fun y => Real.log (F (x + y))) (C := L + 2) (α := 1) (r := r)
    (by rw [hfin]; norm_num) (ae_restrict_of_forall_mem measurableSet_ball key) hmeas
  have hmp := measurePreserving_add_left (volume : Measure (I2 → ℝ)) x
  have hemb := measurableEmbedding_addLeft x
  rw [← hmp.integrableOn_comp_preimage hemb (f := fun z => Real.log (F z)) (s := ball x r)]
  refine h1.congr_set_ae ?_
  have : (fun y => x + y) ⁻¹' ball x r = ball 0 r := by
    ext y; simp [dist_eq_norm]
  rw [this]

theorem ksw_log_locallyIntegrable {F : (I2 → ℝ) → ℝ} (hc : Continuous F) (hnn : ∀ x, 0 ≤ F x)
    {B0 : ℝ} (hB0 : ∀ x, F x ≤ B0)
    (hnode : ∀ x, F x = 0 → ∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ y : I2 → ℝ, ‖y‖ ≤ δ → c * ‖y‖ ^ 2 ≤ F (x + y)) :
    LocallyIntegrable (fun x => Real.log (F x)) volume := by
  intro x
  by_cases hx : F x = 0
  · obtain ⟨c, hc0, δ, hδ, hlow⟩ := hnode x hx
    obtain ⟨r, hr, hint⟩ := ksw_log_integrableOn_ball hc hB0 hx hc0 hδ hlow
    exact ⟨ball x r, ball_mem_nhds x hr, hint⟩
  · have hpos : 0 < F x := lt_of_le_of_ne (hnn x) (Ne.symm hx)
    have hnb : {z | 0 < F z} ∈ 𝓝 x := hc.continuousAt.eventually (lt_mem_nhds hpos)
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 hnb
    refine ⟨closedBall x (r / 2), closedBall_mem_nhds x (by positivity), ?_⟩
    refine ContinuousOn.integrableOn_compact (isCompact_closedBall x (r / 2)) ?_
    intro z hz
    have hz' : z ∈ ball x r := by
      have := mem_closedBall.1 hz
      rw [mem_ball]; linarith
    exact (Real.continuousAt_log (ne_of_gt (hsub hz'))).comp_continuousWithinAt
      hc.continuousWithinAt

/-! ### Assembly from the hypotheses of `Theorem1Statement` -/

/-- The hypotheses of `Theorem1Statement` on `(P, zeros, H)`. -/
def KSWHyp (P : TorusPoint → ℝ) {m : ℕ} (zeros : Fin (m + 1) → TorusPoint)
    (H : Fin (m + 1) → Hessian) : Prop :=
  AnalyticOnNhd ℝ (P ∘ torusChart) Set.univ ∧ Function.Injective zeros ∧
    (∀ p, unitTorus p → 0 ≤ P p ∧ (P p = 0 ↔ p ∈ Set.range zeros)) ∧
    (∀ j, positiveNode P (zeros j) (H j))

variable {P : TorusPoint → ℝ} {m : ℕ} {zeros : Fin (m + 1) → TorusPoint}
  {H : Fin (m + 1) → Hessian}

/-- Chart coordinates of the nodes. -/
def kswNodes (zeros : Fin (m + 1) → TorusPoint) : Fin (m + 1) → I2 → ℝ :=
  fun j => kswNodeCoord (zeros j)

theorem KSWHyp.contDiff (h : KSWHyp P zeros H) : ContDiff ℝ ∞ (P ∘ torusChart) :=
  h.1.contDiff

theorem ksw_chart_periodic (P : TorusPoint → ℝ) (x : I2 → ℝ) (k : I2 → ℤ) :
    (P ∘ torusChart) (x + kswLat k) = (P ∘ torusChart) x := by
  simp [Function.comp, ksw_torusChart_add_lat]

theorem KSWHyp.nonneg (h : KSWHyp P zeros H) (x : I2 → ℝ) : 0 ≤ (P ∘ torusChart) x :=
  (h.2.2.1 _ (ksw_torusChart_unit x)).1

theorem KSWHyp.continuous (h : KSWHyp P zeros H) : Continuous (P ∘ torusChart) :=
  h.contDiff.continuous

theorem KSWHyp.zero_iff (h : KSWHyp P zeros H) (x : I2 → ℝ) :
    (P ∘ torusChart) x = 0 ↔ ∃ j k, x = kswNodes zeros j + kswLat k := by
  have hu : ∀ j, torusChart (kswNodes zeros j) = zeros j := fun j =>
    ksw_torusChart_nodeCoord (h.2.2.2 j).1
  simp only [Function.comp]
  rw [(h.2.2.1 _ (ksw_torusChart_unit x)).2]
  constructor
  · rintro ⟨j, hj⟩
    have : torusChart x = torusChart (kswNodes zeros j) := by rw [hu, hj]
    obtain ⟨k, hk⟩ := ksw_torusChart_eq_iff.1 this
    exact ⟨j, k, hk⟩
  · rintro ⟨j, k, hk⟩
    refine ⟨j, ?_⟩
    rw [hk, ksw_torusChart_add_lat, hu]

/-- Quadratic lower bound near the nodes, uniform in the finitely many nodes. -/
theorem KSWHyp.near_lower (h : KSWHyp P zeros H) :
    ∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ (j : Fin (m + 1)) (y : I2 → ℝ), ‖y‖ ≤ δ →
      c * ‖y‖ ^ 2 ≤ (P ∘ torusChart) (kswNodes zeros j + y) := by
  have hj := fun j => ksw_near_lower (h.2.2.2 j)
  choose c hc δ hδ hb using hj
  have : Nonempty (Fin (m + 1)) := ⟨0⟩
  refine ⟨Finset.univ.inf' Finset.univ_nonempty c, ?_, Finset.univ.inf' Finset.univ_nonempty δ, ?_,
    fun j y hy => ?_⟩
  · exact (Finset.lt_inf'_iff _).2 fun j _ => hc j
  · exact (Finset.lt_inf'_iff _).2 fun j _ => hδ j
  · have h1 : Finset.univ.inf' Finset.univ_nonempty δ ≤ δ j := Finset.inf'_le _ (Finset.mem_univ j)
    have h2 : Finset.univ.inf' Finset.univ_nonempty c ≤ c j := Finset.inf'_le _ (Finset.mem_univ j)
    calc _ ≤ c j * ‖y‖ ^ 2 := by gcongr
      _ ≤ _ := hb j y (hy.trans h1)

/-- Positive lower bound away from all nodes (and all their lattice translates). -/
theorem KSWHyp.away_lower (h : KSWHyp P zeros H) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : I2 → ℝ,
      (∀ (j : Fin (m + 1)) (k : I2 → ℤ), δ ≤ ‖x - (kswNodes zeros j + kswLat k)‖) →
        c ≤ (P ∘ torusChart) x :=
  ksw_away_lower h.continuous (fun x k => ksw_chart_periodic P x k) h.nonneg (kswNodes zeros)
    (fun x hx => (h.zero_iff x).1 hx) hδ

/-- Derivative bounds: global bounds on `F`, `F'`, `F''` and all iterated derivatives, and
the quadratic upper bounds at every zero. -/
theorem KSWHyp.deriv_bounds (h : KSWHyp P zeros H) :
    (∀ n : ℕ, ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ n (P ∘ torusChart) x‖ ≤ B) ∧
    ∃ B : ℝ, 0 ≤ B ∧ ∀ q : I2 → ℝ, (P ∘ torusChart) q = 0 → ∀ y : I2 → ℝ,
      ‖fderiv ℝ (P ∘ torusChart) (q + y)‖ ≤ B * ‖y‖ ∧
        |(P ∘ torusChart) (q + y)| ≤ B * ‖y‖ ^ 2 := by
  refine ⟨fun n => ksw_iteratedFDeriv_bdd h.contDiff (ksw_chart_periodic P) n, ?_⟩
  obtain ⟨B0, B1, B2, -, -, h2⟩ := ksw_deriv_bdd h.contDiff (ksw_chart_periodic P)
  exact ⟨B2, (norm_nonneg _).trans (h2 0), fun q hq y =>
    ksw_node_upper h.contDiff h.nonneg hq h2 y⟩

/-- Local integrability of `log (P ∘ torusChart)`, hence integrability on the unit cube. -/
theorem KSWHyp.log_locallyIntegrable (h : KSWHyp P zeros H) :
    LocallyIntegrable (fun x => Real.log ((P ∘ torusChart) x)) volume := by
  obtain ⟨c, hc, δ, hδ, hb⟩ := h.near_lower
  obtain ⟨B0, h0⟩ := ksw_periodic_bdd h.continuous (ksw_chart_periodic P)
  refine ksw_log_locallyIntegrable h.continuous h.nonneg
    (B0 := B0) (fun x => (le_abs_self _).trans (by simpa using h0 x)) ?_
  intro x hx
  obtain ⟨j, k, rfl⟩ := (h.zero_iff x).1 hx
  refine ⟨c, hc, δ, hδ, fun y hy => ?_⟩
  have := hb j y hy
  rwa [add_assoc, add_comm (kswLat k) y, ← add_assoc, ksw_chart_periodic] at *

theorem KSWHyp.log_integrableOn_cube (h : KSWHyp P zeros H) :
    IntegrableOn (fun x => Real.log ((P ∘ torusChart) x)) (Icc (0 : I2 → ℝ) 1) volume :=
  h.log_locallyIntegrable.integrableOn_isCompact isCompact_Icc

end

end TiltedIsing.KSWDraft
