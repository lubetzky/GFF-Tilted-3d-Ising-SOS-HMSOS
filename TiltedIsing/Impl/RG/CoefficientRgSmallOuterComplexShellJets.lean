-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowComplexHistory
public import TiltedIsing.Impl.RG.CoefficientRgShellControlGevrey
import TiltedIsing.Impl.RG.CoefficientRgShellControlAbsorbed
import TiltedIsing.Impl.RG.DressedDispersionFixedSpatialSource
import TiltedIsing.Impl.RG.DressedDispersionSourceAdaptedCurvatureFourier
import TiltedIsing.Impl.RG.RunningCurvatureComplexShell
import Mathlib.Tactic

/-! # Uniform rescaled symbols for complex causal shells -/

public section

namespace TiltedIsing.Impl.RG

open Filter
open scoped ContDiff Topology

/-- The scale-one form of the actual multiplier, with complex current
absorption and relative curvature. The reference value has `μ = 0`. -/
@[expose] noncomputable def coefficientRgComplexRescaledRunningShell
    (D : AdaptedInfraredCutoffData) (j : ℕ) (w : Fin 2) (z μ : ℂ)
    (q : ℝ × ℝ) : ℂ :=
  ((1 + z) * (adaptedRescaledShellCutoff D j q : ℂ)) /
    ((1 + z * (D.shell.chi (D.A q) : ℂ)) * linearDispersion D.shell w q +
      μ * normalizedRescaledDispersionRemainder D.shell j w q)

/-- The causal multiplier rescales to the same complex rational symbol
on every shell (Lemma 5.20 [`lem:running-curvature`]). -/
theorem coefficientRgComplexShells_rescaled (D : AdaptedInfraredCutoffData)
    (z : ℕ → ℂ) (reference : Bool) (j : ℕ) (w : Fin 2) :
    let s := infraredScale D.shell j
    let Z := criticalComplexCumulativeNormalization z (j - 1)
    shellRescaledMultiplier (criticalComplexShells D z reference j w) s =
      coefficientRgComplexRescaledRunningShell D j w (z j) (if reference then 0 else (s : ℂ) / Z) := by
  intro s Z
  funext q
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hcut : adaptedInfraredCutoff D j (s • q) = D.shell.chi (D.A q) := by
    change D.shell.chi (D.A (s⁻¹ • (s • q))) = _
    rw [smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  have hL : linearDispersion D.shell w (s • q) =
      (s : ℂ) * linearDispersion D.shell w q := by
    simp [linearDispersion, map_smul, RCLike.real_smul_eq_coe_mul]
  have hE :
      localDispersion D.shell w (s • q) - linearDispersion D.shell w (s • q) =
        (s : ℂ) ^ 2 * normalizedRescaledDispersionRemainder D.shell j w q := by
    change _ = (s : ℂ) ^ 2 *
      ((localDispersion D.shell w (s • q) - linearDispersion D.shell w (s • q)) / (s : ℂ) ^ 2)
    field_simp
  let f := (adaptedRescaledShellCutoff D j q : ℂ)
  let A := (1 + z j * (D.shell.chi (D.A q) : ℂ)) * linearDispersion D.shell w q
  let B := (if reference then 0 else (s : ℂ) / Z) *
    normalizedRescaledDispersionRemainder D.shell j w q
  have hden :
      (if reference then
        (1 + z j * (adaptedInfraredCutoff D j (s • q) : ℂ)) * linearDispersion D.shell w (s • q)
       else
        (1 + z j * (adaptedInfraredCutoff D j (s • q) : ℂ)) * linearDispersion D.shell w (s • q) +
          (localDispersion D.shell w (s • q) - linearDispersion D.shell w (s • q)) / Z) =
        (s : ℂ) * (A + B) := by
    rw [hcut, hE, hL]
    cases reference <;> simp [A, B, div_eq_mul_inv, pow_two] <;> ring
  change (s : ℂ) * ((1 + z j) * ((adaptedInfraredShellCutoff D j (s • q) : ℂ) /
    (if reference then
      (1 + z j * (adaptedInfraredCutoff D j (s • q) : ℂ)) * linearDispersion D.shell w (s • q)
     else
      (1 + z j * (adaptedInfraredCutoff D j (s • q) : ℂ)) * linearDispersion D.shell w (s • q) +
        (localDispersion D.shell w (s • q) - linearDispersion D.shell w (s • q)) / Z))) = _
  have hcutscale : adaptedInfraredShellCutoff D j (s • q) =
      adaptedRescaledShellCutoff D j q := adaptedInfraredShellCutoff_rescale D j q
  rw [hden, hcutscale]
  change (s : ℂ) * ((1 + z j) * (f / ((s : ℂ) * (A + B)))) = ((1 + z j) * f) / (A + B)
  simp only [div_eq_mul_inv, mul_inv_rev]
  calc
    _ = ((s : ℂ) * (s : ℂ)⁻¹) * ((1 + z j) * f * (A + B)⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hsC, one_mul]

private theorem complexShell_ballJets_of_frechet {f : ℝ × ℝ → ℂ} {A B R : ℝ}
    (hf : ContDiff ℝ ∞ f)
    (hj : ∀ q, ‖q‖ ≤ R → ∀ n,
      ‖iteratedFDeriv ℝ n f q‖ ≤ A * B ^ n * (Nat.factorial n : ℝ) ^ 2) :
    AdaptedRemainderBallJets f A B R :=
  fun q hq a b => (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ hf.contDiffOn q
    (Set.mem_univ q) a b).trans (hj q hq _)

private theorem shellDivide_uniformJets_of_closed_support
    {ι : Type*} (K : ι → Set (ℝ × ℝ)) (hclosed : ∀ i, IsClosed (K i))
    (cut l : ι → ℝ × ℝ → ℂ) {δ A F R : ℝ}
    (hδ : 0 < δ) (hA : 0 < A) (hF : 0 < F) (hR : 0 < R)
    (hcut : ∀ i, ContDiff ℝ ∞ (cut i)) (hl : ∀ i, ContDiff ℝ ∞ (l i))
    (hsupp : ∀ i, Function.support (cut i) ⊆ K i)
    (hcutJets : ∀ i q a b, ‖shellMultiPartial (cut i) (a, b) q‖ ≤
      F * R ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2)
    (hden : ∀ i q, q ∈ K i → δ ≤ ‖l i q‖ ∧
      ∀ a b, ‖shellMultiPartial (l i) (a, b) q‖ ≤
        A * R ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2) :
    ∃ C T : ℝ, 0 < C ∧ 0 < T ∧
      ∀ i, ContDiff ℝ ∞ (fun q => cut i q / l i q) ∧
        ∀ q a b, ‖shellMultiPartial (fun x => cut i x / l i x) (a, b) q‖ ≤
          C * T ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := by
  let T := R + 4 * R * (1 + δ⁻¹ * A)
  have hT : 0 < T := by dsimp [T]; positivity
  refine ⟨F * δ⁻¹, 2 * T, by positivity, by positivity, fun i => ?_⟩
  let V := {x | l i x ≠ 0}
  have hV : IsOpen V := isOpen_ne_fun (hl i).continuous continuous_const
  have hnear (q : ℝ × ℝ) (hq : q ∉ K i) :
      (fun x => cut i x / l i x) =ᶠ[𝓝 q] (fun _ => (0 : ℂ)) := by
    filter_upwards [(hclosed i).isOpen_compl.mem_nhds hq] with x hx
    rw [Function.notMem_support.mp (fun h => hx (hsupp i h)), zero_div]
  refine ⟨?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro q
    by_cases hq : q ∈ K i
    · have hne := norm_pos_iff.mp (hδ.trans_le (hden i q hq).1)
      change ContDiffAt ℝ ∞ (fun x => cut i x * (l i x)⁻¹) q
      exact (hcut i).contDiffAt.mul ((hl i).contDiffAt.inv hne)
    · exact contDiffAt_const.congr_of_eventuallyEq (hnear q hq)
  · intro q a b
    by_cases hq : q ∈ K i
    · obtain ⟨hlo, hj⟩ := hden i q hq
      have hRT : R ≤ T := by dsimp [T]; linarith [show 0 ≤ 4 * R * (1 + δ⁻¹ * A) by positivity]
      have hqV : q ∈ V := norm_pos_iff.mp (hδ.trans_le hlo)
      have hinv (u v : ℕ) :
          ‖shellMultiPartial (fun x => (l i x)⁻¹) (u, v) q‖ ≤
            δ⁻¹ * T ^ (u + v) * (Nat.factorial (u + v) : ℝ) ^ 2 := by
        refine (shellMultiPartial_inverse_gevreyTwo hV (hl i).contDiffOn
          (fun _ hx => hx) q hqV δ A R hδ hA hR hlo hj u v).trans ?_
        have hRT : 4 * R * (1 + δ⁻¹ * A) ≤ T := by dsimp [T]; linarith
        gcongr
      simp only [div_eq_mul_inv]
      exact shellMultiPartial_mul_gevreyTwo_bound hV (hcut i).contDiffOn
        ((hl i).contDiffOn.inv (fun _ hx => hx)) q hqV F δ⁻¹ T hF.le
        (by positivity) hT.le (fun u v => (hcutJets i q u v).trans (by gcongr))
        hinv a b
    · simp only [shellMultiPartial, ← infraredDirectionalJet_eq_partialX,
        ← infraredDirectionalJet_eq_partialY]
      rw [(infraredDirectionalJet_congr (1, 0) a
        (infraredDirectionalJet_congr (0, 1) b (hnear q hq))).eq_of_nhds]
      simp [infraredDirectionalJet_const]
      positivity

/-- The complex symbols and their signed curvature marks have uniform
smoothness and Gevrey bounds when the tangent chart and the scale-one
Taylor jets have common bounds. Both parameters range over complex balls
with radii fixed before the chart point and scale (the proof of Lemma 5.20 [`lem:running-curvature`]). -/
theorem coefficientRgSmallOuterComplexShell_uniformJets
    {ι : Type*} (D : ι → AdaptedInfraredCutoffData) (χ : ℝ × ℝ → ℝ)
    (hχ : IsGevreyTwo χ) (hprofile : ∀ i, (D i).shell.chi = χ)
    {M I E Q : ℝ} (hM : 0 < M) (hI : 0 < I) (hE : 0 < E) (hQ : 0 < Q)
    (hmap : ∀ i, ‖(D i).A.toContinuousLinearMap‖ ≤ M)
    (hinv : ∀ i, ‖(D i).A.symm.toContinuousLinearMap‖ ≤ I)
    (hjet : ∀ i j w q, ‖q‖ ≤ 2 * max I 1 → ∀ n,
      ‖iteratedFDeriv ℝ n (normalizedRescaledDispersionRemainder (D i).shell j w) q‖ ≤
        E * Q ^ n * (Nat.factorial n : ℝ) ^ 2) :
    ∃ α t A B : ℝ, 0 < α ∧ α ≤ 1 / 4 ∧ 0 < t ∧ 0 < A ∧ 0 < B ∧
      ∀ i j w (z μ : ℂ), ‖z‖ ≤ α → ‖μ‖ ≤ t →
        let G := coefficientRgComplexRescaledRunningShell (D i) j w z μ
        let G₀ := coefficientRgComplexRescaledRunningShell (D i) j w z 0
        let V := fun q => (‖μ‖ : ℂ)⁻¹ * (G q - G₀ q)
        (ContDiff ℝ ∞ G ∧
          ∀ q a b, ‖shellMultiPartial G (a, b) q‖ ≤
            A * B ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2) ∧
        (ContDiff ℝ ∞ G₀ ∧
          ∀ q a b, ‖shellMultiPartial G₀ (a, b) q‖ ≤
            A * B ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2) ∧
        (ContDiff ℝ ∞ V ∧
          ∀ q a b, ‖shellMultiPartial V (a, b) q‖ ≤
            A * B ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2) := by
  let R := 2 * max I 1
  have hR : 0 < R := by dsimp [R]; positivity
  let X (i : ι) (q : ℝ × ℝ) : ℂ := (D i).shell.chi ((D i).A q)
  let χC (q : ℝ × ℝ) : ℂ := χ q
  let χdiff (q : ℝ × ℝ) : ℂ := χC q - χC ((2 : ℝ) • q)
  have hχC : IsGevreyTwo χC := isGevreyTwo_ofReal hχ
  have hχdiff : IsGevreyTwo χdiff := isGevreyTwo_sub hχC
    (isGevreyTwo_comp_continuousLinearMap χC hχC
      ((2 : ℝ) • ContinuousLinearMap.id ℝ (ℝ × ℝ)))
  obtain ⟨C, P, hC, hP, hxs, hxj⟩ :=
    uniformGevreyTwo_comp_linearMap χC hχC (fun i => (D i).A.toContinuousLinearMap) M hM.le hmap
  obtain ⟨F, H, hF, hH, hfs, hfj⟩ :=
    uniformGevreyTwo_comp_linearMap χdiff hχdiff (fun i => (D i).A.toContinuousLinearMap)
      M hM.le hmap
  let α := min (1 / 4 : ℝ) (1 / (2 * C))
  let t := min 1 ((1 / 8) / E)
  have hα : 0 < α := lt_min (by norm_num) (by positivity)
  have ht : 0 < t := lt_min one_pos (by positivity)
  let L := (R + 1) * (2 * M) + 1
  have hL : 0 < L := by dsimp [L]; positivity
  let S := max (2 * (P + 1)) (max Q H)
  have hS : 0 < S := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let J := {p : ι × ℕ × Fin 2 × ℂ // ‖p.2.2.2‖ ≤ α}
  let cut (p : J) (q : ℝ × ℝ) : ℂ := (1 + p.val.2.2.2) *
    (adaptedRescaledShellCutoff (D p.val.1) p.val.2.1 q : ℂ)
  let l (p : J) (q : ℝ × ℝ) : ℂ :=
    (1 + p.val.2.2.2 * X p.val.1 q) * linearDispersion (D p.val.1).shell p.val.2.2.1 q
  let e (p : J) := normalizedRescaledDispersionRemainder (D p.val.1).shell p.val.2.1 p.val.2.2.1
  let K (p : J) := criticalRescaledAnnulus (D p.val.1)
  have hsupp (p : J) : Function.support (cut p) ⊆ K p := by
    intro q hq
    apply adaptedRescaledShellCutoff_window (D p.val.1) p.val.2.1 q
    intro hzero
    exact hq (by simp [cut, hzero])
  have hcutEq (p : J) : cut p = fun q => (1 + p.val.2.2.2) * χdiff ((D p.val.1).A q) := by
    funext q
    simp [cut, χdiff, χC, adaptedRescaledShellCutoff, hprofile]
  have hcutSm (p : J) : ContDiff ℝ ∞ (cut p) := by rw [hcutEq]; exact contDiff_const.mul (hfs _)
  have hcutJ (p : J) : ∀ q a b, ‖shellMultiPartial (cut p) (a, b) q‖ ≤
      (2 * F) * S ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := by
    intro q a b
    have hnorm : ‖1 + p.val.2.2.2‖ ≤ 2 := by
      have hb := p.property.trans (min_le_left _ _ : α ≤ 1 / 4)
      exact (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    have hs : ContDiff ℝ ∞ (fun q => χdiff ((D p.val.1).A q)) := hfs p.val.1
    rw [hcutEq, shellMultiPartial_const_mul hs, norm_mul]
    have hj := (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ (hfs p.val.1).contDiffOn
      q (Set.mem_univ q) a b).trans (hfj p.val.1 (a + b) q)
    calc
      _ ≤ 2 * (F * H ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2) :=
        mul_le_mul hnorm hj (norm_nonneg _) (by norm_num)
      _ ≤ (2 * F) * S ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := by
        rw [← mul_assoc, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hH.le ((le_max_right Q H).trans (le_max_right _ _)) _) (by positivity))
          (sq_nonneg _)
  have hxEq (i : ι) : X i = fun q => χC ((D i).A q) := by
    funext q
    simp [X, χC, hprofile]
  have hxs' (i : ι) : ContDiff ℝ ∞ (X i) := hxEq i ▸ hxs i
  have hlSm (p : J) : ContDiff ℝ ∞ (l p) :=
    (contDiff_const.add (contDiff_const.mul (hxs' _))).mul ((D _).shell.differential _).contDiff
  have heSm (p : J) : ContDiff ℝ ∞ (e p) := normalizedRescaledDispersionRemainder_contDiff _ _ _
  have hden (p : J) (q : ℝ × ℝ) (hq : q ∈ K p) :
      (1 / 4 : ℝ) ≤ ‖l p q‖ ∧
      (∀ a b, ‖shellMultiPartial (l p) (a, b) q‖ ≤
        ((1 + C) * L) * S ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2) ∧
      (∀ a b, ‖shellMultiPartial (e p) (a, b) q‖ ≤
        E * S ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2) := by
    let i := p.val.1
    let z := p.val.2.2.2
    let d := (D i).shell.differential p.val.2.2.1
    let u (q : ℝ × ℝ) := 1 + z * X i q
    have hu : ContDiff ℝ ∞ u := contDiff_const.add (contDiff_const.mul (hxs' i))
    have hz : ‖z‖ ≤ α := p.property
    have hz₁ : ‖z‖ ≤ 1 := hz.trans ((min_le_left _ _ : α ≤ 1 / 4).trans (by norm_num))
    have hxj' := complexShell_ballJets_of_frechet (R := R) (hxs' i) (fun x _ n => by rw [hxEq]; exact hxj i n x)
    have hqR : ‖q‖ ≤ R := (criticalRescaledAnnulus_norm_le (D i) hq).trans
      (mul_le_mul_of_nonneg_left (max_le_max (hinv i) le_rfl) (by norm_num))
    refine ⟨?_, ?_, adaptedRemainderBallJets_mono
      (complexShell_ballJets_of_frechet (heSm p) (hjet i _ _)) le_rfl hQ.le
      ((le_max_left Q H).trans (le_max_right _ _)) q hqR⟩
    · have hx : ‖X i q‖ ≤ C := by simpa [hxEq i] using hxj i 0 q
      have hzc : ‖z * X i q‖ ≤ 1 / 2 := by
        rw [norm_mul]
        refine (mul_le_mul hz hx (norm_nonneg _) hα.le).trans ?_
        have h := (le_div_iff₀ (by positivity : 0 < 2 * C)).mp (min_le_right (1 / 4) (1 / (2 * C)))
        dsimp [α]; linarith
      have hlo : 1 / 2 ≤ ‖u q‖ := (by linarith : (1 / 2 : ℝ) ≤ 1 - ‖z * X i q‖).trans norm_one_add_ge
      have hlin : 1 / 2 ≤ ‖d q‖ := by
        change 1 / 2 ≤ ‖linearDispersion (D i).shell p.val.2.2.1 q‖
        rw [adaptedLinearDispersion_norm]
        exact hq.1
      change 1 / 4 ≤ ‖u q * d q‖
      rw [norm_mul]
      exact (by norm_num : (1 / 4 : ℝ) = (1 / 2) * (1 / 2)).le.trans
        (mul_le_mul hlo hlin (by norm_num) (norm_nonneg _))
    · have hd : ‖d‖ ≤ 2 * M := by
        apply d.opNorm_le_bound (by positivity)
        intro x
        change ‖linearDispersion (D i).shell p.val.2.2.1 x‖ ≤ _
        rw [adaptedLinearDispersion_norm]
        calc
          _ ≤ Real.sqrt 2 * ‖(D i).A x‖ := momentumNorm_le_sqrt_two_mul_productNorm _
          _ ≤ 2 * (M * ‖x‖) := mul_le_mul ((Real.sqrt_le_left (by norm_num)).mpr (by norm_num))
            (((D i).A.toContinuousLinearMap.le_opNorm x).trans
              (mul_le_mul_of_nonneg_right (hmap i) (norm_nonneg _))) (norm_nonneg _) (by norm_num)
          _ = _ := by ring
      have hdj : AdaptedRemainderBallJets d L 1 R :=
        adaptedRemainderBallJets_mono (adaptedRemainderLinearCoordinate_ballJets d hR.le)
          (by dsimp [L]; gcongr) zero_le_one le_rfl
      have huj : AdaptedRemainderBallJets u (1 + C) P R := by
        intro x hx a b
        rw [show u = fun x => (1 : ℂ) + z * X i x from rfl,
          shellMultiPartial_add_const_mul contDiff_const (hxs' i)]
        have hj := hxj' x hx a b
        by_cases hab : a + b = 0
        · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
          simp only [shellMultiPartial, shellPartialXIterate, shellPartialYIterate, Nat.zero_add,
            pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one] at hj ⊢
          exact (norm_add_le _ _).trans (by rw [norm_one, norm_mul]; nlinarith [norm_nonneg (X i x)])
        · rw [congrFun (shellMultiPartial_const a b 1 (by omega)) x, zero_add, norm_mul]
          exact ((mul_le_of_le_one_left (norm_nonneg _) hz₁).trans hj).trans (by gcongr; linarith)
      exact adaptedRemainderBallJets_mono (adaptedRemainderBallJets_mul hu d.contDiff
        (by positivity) hP hL one_pos huj hdj) le_rfl (by positivity) (le_max_left _ _) q hqR
  obtain ⟨A₀, B₀, hA₀, hB₀, href⟩ :=
    shellDivide_uniformJets_of_closed_support K (fun p => criticalRescaledAnnulus_isClosed (D p.val.1))
      cut l (by norm_num : 0 < (1 / 4 : ℝ)) (by positivity : 0 < (1 + C) * L)
      (by positivity : 0 < 2 * F) hS hcutSm hlSm hsupp hcutJ
      (fun p q hq => ⟨(hden p q hq).1, (hden p q hq).2.1⟩)
  let P := {p : J × ℂ // ‖p.2‖ ≤ t}
  let E' (p : P) (q : ℝ × ℝ) := runningCurvaturePhase p.val.2 * e p.val.1 q
  let r (p : P) := ‖p.val.2‖
  have hPhase (μ : ℂ) : ‖runningCurvaturePhase μ‖ ≤ 1 := by
    rw [runningCurvaturePhase, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg μ)]
    exact div_le_one_of_le₀ le_rfl (norm_nonneg μ)
  have he'Sm (p : P) : ContDiff ℝ ∞ (E' p) := contDiff_const.mul (heSm p.val.1)
  have he'J (p : P) q (hq : q ∈ K p.val.1) a b :
      ‖shellMultiPartial (E' p) (a, b) q‖ ≤
        E * S ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := by
    rw [show E' p = fun q => runningCurvaturePhase p.val.2 * e p.val.1 q from rfl,
      shellMultiPartial_const_mul (heSm p.val.1), norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hPhase _)).trans ((hden p.val.1 q hq).2.2 a b)
  have hr₁ (p : P) : r p ≤ 1 := p.property.trans (min_le_left _ _)
  have hrE (p : P) : r p * E ≤ (1 / 4 : ℝ) / 2 := by
    convert (le_div_iff₀ hE).mp (p.property.trans (min_le_right (1 : ℝ) ((1 / 8) / E))) using 1
    norm_num
  obtain ⟨A₁, B₁, hA₁, hB₁, herr⟩ :=
    runningCurvatureErrorSymbol_uniform_jets_family_of_closed_support (fun p : P => K p.val.1)
      (fun p => criticalRescaledAnnulus_isClosed (D p.val.1.val.1)) (fun p => cut p.val.1)
      (fun p => l p.val.1) E' r (1 / 4) ((1 + C) * L) E (2 * F) S (by norm_num)
      (by positivity) hE (by positivity) hS (fun p => hcutSm p.val.1)
      (fun p => hlSm p.val.1) he'Sm (fun p => hsupp p.val.1) (fun p => hcutJ p.val.1)
      (fun p q hq => ⟨(hden p.val.1 q hq).1, (hden p.val.1 q hq).2.1, he'J p q hq⟩)
      (fun _ => norm_nonneg _) hr₁ hrE
  refine ⟨α, t, A₀ + A₁, max B₀ B₁, hα, min_le_left _ _, ht, add_pos hA₀ hA₁,
    hB₀.trans_le (le_max_left _ _), ?_⟩
  intro i j w z μ hz hμ G G₀ V
  let p : J := ⟨(i, j, w, z), hz⟩
  let p' : P := ⟨(p, μ), hμ⟩
  let Eμ := runningCurvatureErrorSymbol (cut p) (l p) (E' p') (r p')
  have hmul (q : ℝ × ℝ) : (r p' : ℂ) * E' p' q = μ * e p q := by
    change (‖μ‖ : ℂ) * (runningCurvaturePhase μ * e p q) = _
    rw [← mul_assoc, runningCurvature_norm_mul_phase]
  have hne (q : ℝ × ℝ) (hq : q ∈ K p) :
      l p q ≠ 0 ∧ l p q + (r p' : ℂ) * E' p' q ≠ 0 := by
    have hlo := (hden p q hq).1
    have he := he'J p' q hq 0 0
    simp only [shellMultiPartial, shellPartialXIterate, shellPartialYIterate, Nat.zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, one_pow, mul_one] at he
    have hpert : ‖(r p' : ℂ) * E' p' q‖ ≤ (1 / 4 : ℝ) / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg μ)]
      exact (mul_le_mul_of_nonneg_left he (norm_nonneg μ)).trans (hrE p')
    refine ⟨norm_pos_iff.mp ((by norm_num : 0 < (1 / 4 : ℝ)).trans_le hlo), norm_pos_iff.mp ?_⟩
    have h := norm_sub_le (l p q + (r p' : ℂ) * E' p' q) ((r p' : ℂ) * E' p' q)
    rw [add_sub_cancel_right] at h
    linarith
  have hsEμ : ContDiff ℝ ∞ Eμ :=
    runningCurvatureErrorSymbol_contDiff_of_closed_support (criticalRescaledAnnulus_isClosed (D i))
      (hcutSm p) (hlSm p) (he'Sm p') (r p') (hsupp p) hne
  have hG₀ : G₀ = fun q => cut p q / l p q := by
    funext q
    simp only [G₀, coefficientRgComplexRescaledRunningShell, zero_mul, add_zero]
    rfl
  have hG : G = fun q => G₀ q + (-(r p' : ℂ)) * Eμ q := by
    funext q
    have hfull : G q = cut p q / (l p q + (r p' : ℂ) * E' p' q) := by
      rw [hmul]
      rfl
    rw [hfull, hG₀]
    by_cases hq : q ∈ K p
    · have h := runningCurvature_reciprocal_sub (f := cut p q) (hne q hq).1 (hne q hq).2
      have heq : cut p q / (l p q + (r p' : ℂ) * E' p' q) - cut p q / l p q =
          -(r p' : ℂ) * Eμ q := by
        rw [h]
        simp only [Eμ, runningCurvatureErrorSymbol, div_eq_mul_inv, mul_inv_rev]
        ring
      exact (sub_eq_iff_eq_add.mp heq).trans (add_comm _ _)
    · have hc : cut p q = 0 := Function.notMem_support.mp (fun h => hq (hsupp p h))
      simp [hc, Eμ, runningCurvatureErrorSymbol]
  have hV : V = fun q => (‖μ‖ : ℂ)⁻¹ * (-(‖μ‖ : ℂ)) * Eμ q := by
    funext q
    change (‖μ‖ : ℂ)⁻¹ * (G q - G₀ q) = _
    rw [hG]
    ring
  have hsm₀ : ContDiff ℝ ∞ G₀ := hG₀.symm ▸ (href p).1
  have hrNorm : ‖-(r p' : ℂ)‖ ≤ 1 := by
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg μ)]
    exact hr₁ p'
  have hVNorm : ‖(‖μ‖ : ℂ)⁻¹ * (-(‖μ‖ : ℂ))‖ ≤ 1 := by
    rw [norm_mul, norm_inv, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg μ)]
    simpa only [div_eq_mul_inv, mul_comm] using
      (div_le_one_of_le₀ (le_refl ‖μ‖) (norm_nonneg μ))
  have hbound₀ q a b : ‖shellMultiPartial G₀ (a, b) q‖ ≤
      A₀ * max B₀ B₁ ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := by
    rw [hG₀]
    exact ((href p).2 q a b).trans (by gcongr; exact le_max_left _ _)
  have hbound₁ q a b : ‖shellMultiPartial Eμ (a, b) q‖ ≤
      A₁ * max B₀ B₁ ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 :=
    (herr p' q a b).trans (by gcongr; exact le_max_right _ _)
  refine ⟨⟨by rw [hG]; exact hsm₀.add (contDiff_const.mul hsEμ), ?_⟩,
    ⟨hsm₀, ?_⟩, ⟨by rw [hV]; exact contDiff_const.mul hsEμ, ?_⟩⟩
  · intro q a b
    rw [hG, shellMultiPartial_add_const_mul hsm₀ hsEμ]
    calc
      _ ≤ ‖shellMultiPartial G₀ (a, b) q‖ + ‖-(r p' : ℂ) * shellMultiPartial Eμ (a, b) q‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_mul]
        calc
          _ ≤ _ := add_le_add (hbound₀ q a b)
            ((mul_le_of_le_one_left (norm_nonneg _) hrNorm).trans (hbound₁ q a b))
          _ = _ := by ring
  · intro q a b
    exact (hbound₀ q a b).trans (by gcongr; linarith)
  · intro q a b
    rw [hV, shellMultiPartial_const_mul hsEμ, norm_mul]
    exact ((mul_le_of_le_one_left (norm_nonneg _) hVNorm).trans (hbound₁ q a b)).trans
      (by gcongr; linarith)

end TiltedIsing.Impl.RG
