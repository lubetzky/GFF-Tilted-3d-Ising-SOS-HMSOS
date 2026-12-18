-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.HeightCurrentScaling
public import TiltedIsing.Impl.Transfer.HmsosDiagonalFrozenPairingShift
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPalmPatch
import Mathlib.Tactic

/-! # Centered height summation by parts (the proof of Theorem 5.58 [`thm:dimer-height-gff`]) -/

@[expose] public section

open Filter MeasureTheory Set
open scoped RealInnerProductSpace SchwartzMap Topology
open TiltedIsing.Impl.Height TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer

namespace TiltedIsing.Impl.RG.Weak51

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- A lattice site in Euclidean coordinates. -/
def packet10LatticeSite (x : Packet10Site) : Plane :=
  referenceLatticePoint ((finTwoArrowEquiv ℤ).symm x)

/-- The centered height under the single law used by the covariance and edge-source statements. -/
noncomputable def packet10CenteredHeight (ν : StationaryErgodicLozengeLaw)
    (M : PlaneHoneycombMatching) (x : Packet10Site) : ℝ :=
  (matchingHeight M x : ℝ) +
    (lozengeOrientationDensity ν 0 * (x.1 : ℝ) + lozengeOrientationDensity ν 1 * (x.2 : ℝ))

private theorem centeredHeight_growth
    (ν : StationaryErgodicLozengeLaw) (M : PlaneHoneycombMatching) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Packet10Site,
      |packet10CenteredHeight ν M x| ≤ C * (|(x.1 : ℝ)| + |(x.2 : ℝ)|) := by
  let C := 15 + |lozengeOrientationDensity ν 0| + |lozengeOrientationDensity ν 1|
  refine ⟨C, by dsimp [C]; positivity, fun x => ?_⟩
  have hg (x : Packet10Site) : quantitativeCoordinateChangeG ν M (diagonalPointOfHexCoord x) =
      packet10CenteredHeight ν M x := by
    rw [quantitativeCoordinateChangeG_lattice_centered, coordinateChangeMeanDiagonalLift_lattice]
    unfold packet10CenteredHeight
    ring
  have hzero : packet10CenteredHeight ν M (0, 0) = 0 := by
    simp [packet10CenteredHeight, show matchingHeight M (0, 0) = 0 from matchingHeight_zero M]
  have h := quantitativeCoordinateChangeG_pointwise_difference_le ν M
    (diagonalPointOfHexCoord x) (diagonalPointOfHexCoord (0, 0))
  rw [hg, hg, hzero, sub_zero] at h
  simpa [C, diagonalPointOfHexCoord, coordinateLength] using h

private theorem centeredHeight_east (ν : StationaryErgodicLozengeLaw) (M : PlaneHoneycombMatching)
    (x : Packet10Site) :
    packet10CenteredHeight ν M (x + (1, 0)) - packet10CenteredHeight ν M x =
      -((if M.val (blackVertex x) = 0 then (1 : ℝ) else 0) - lozengeOrientationDensity ν 0) := by
  have h := packet10_eastHeightGradient_source M x
  simp only [packet10CenteredHeight, Prod.fst_add, Prod.snd_add, Int.cast_add, Int.cast_one,
    add_zero] at *
  linarith

private theorem centeredHeight_north (ν : StationaryErgodicLozengeLaw) (M : PlaneHoneycombMatching)
    (x : Packet10Site) :
    packet10CenteredHeight ν M (x + (0, 1)) - packet10CenteredHeight ν M x =
      -((if M.val (blackVertex (x - (1, 0))) = 1 then (1 : ℝ) else 0) - lozengeOrientationDensity ν 1) := by
  have h := packet10_northHeightGradient_source M x
  simp only [packet10CenteredHeight, Prod.fst_add, Prod.snd_add, Int.cast_add, Int.cast_one,
    add_zero] at *
  linarith

private theorem schwartz_centeredHeight_summable (ν : StationaryErgodicLozengeLaw)
    (M : PlaneHoneycombMatching) (a : 𝓢(Plane, ℝ)) (e : Packet10Site) :
    Summable (fun x => a (packet10LatticeSite x) * packet10CenteredHeight ν M (x + e)) := by
  have hb (b : 𝓢(Plane, ℝ)) : Summable (fun x : Packet10Site => |b (packet10LatticeSite x)|) := by
    let bC : 𝓢(Plane, ℂ) := SchwartzMap.postcompCLM Complex.ofRealCLM b
    have h := referenceSchwartz_lattice_norm_summable bC
    have ht := (finTwoArrowEquiv ℤ).symm.summable_iff.mpr h
    change Summable (fun x : Packet10Site => ‖bC (packet10LatticeSite x)‖) at ht
    simpa [bC, SchwartzMap.postcompCLM_apply, Real.norm_eq_abs] using ht
  let c (i : Fin 2) : Plane →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) i
  have hs (i : Fin 2) : Summable (fun x : Packet10Site =>
      |a (packet10LatticeSite x)| * |packet10LatticeSite x i|) := by
    have h := hb (SchwartzMap.smulLeftCLM ℝ (c i) a)
    refine h.congr fun x => ?_
    rw [SchwartzMap.smulLeftCLM_apply_apply (c i).hasTemperateGrowth, smul_eq_mul, abs_mul,
      mul_comm]
    rfl
  obtain ⟨C, hC, hg⟩ := centeredHeight_growth ν M
  let K : ℝ := |(e.1 : ℝ)| + |(e.2 : ℝ)|
  have hh := ((hs 0).add (hs 1)).add ((hb a).mul_right K)
  apply Summable.of_norm_bounded (hh.mul_left C)
  intro x
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  change |a (packet10LatticeSite x)| * |packet10CenteredHeight ν M (x + e)| ≤
    C * (|a (packet10LatticeSite x)| * |packet10LatticeSite x 0| +
      |a (packet10LatticeSite x)| * |packet10LatticeSite x 1| + |a (packet10LatticeSite x)| * K)
  have hx : |((x + e).1 : ℝ)| + |((x + e).2 : ℝ)| ≤
      |packet10LatticeSite x 0| + |packet10LatticeSite x 1| + K := by
    simp only [packet10LatticeSite, referenceLatticePoint, PiLp.toLp_apply,
      finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Prod.fst_add, Prod.snd_add, Int.cast_add, K]
    linarith [abs_add_le (x.1 : ℝ) (e.1 : ℝ), abs_add_le (x.2 : ℝ) (e.2 : ℝ)]
  calc
    _ ≤ |a (packet10LatticeSite x)| * (C *
        (|packet10LatticeSite x 0| + |packet10LatticeSite x 1| + K)) :=
      mul_le_mul_of_nonneg_left ((hg (x + e)).trans (mul_le_mul_of_nonneg_left hx hC))
        (abs_nonneg _)
    _ = _ := by ring

/-- Summation by parts gives the two centered and correctly anchored edge sources once the
lattice divergence is the given weight. The products are summable for Schwartz currents. -/
theorem packet10_centeredHeightSources_of_divergence
    (ν : StationaryErgodicLozengeLaw) (M : PlaneHoneycombMatching)
    (a : Fin 2 → 𝓢(Plane, ℝ)) (w : Packet10Site → ℝ)
    (hw : ∀ x, w x =
      (a 0 (packet10LatticeSite (x - (1, 0))) - a 0 (packet10LatticeSite x)) +
      (a 1 (packet10LatticeSite (x - (0, 1))) - a 1 (packet10LatticeSite x))) :
    (∑' x, packet10CenteredHeight ν M x * w x) =
      (∑' x : Packet10Site, -a 0 (packet10LatticeSite x) *
        ((if M.val (blackVertex x) = 0 then (1 : ℝ) else 0) - lozengeOrientationDensity ν 0)) +
      (∑' x : Packet10Site, -a 1 (packet10LatticeSite (x + (1, 0))) *
        ((if M.val (blackVertex x) = 1 then (1 : ℝ) else 0) - lozengeOrientationDensity ν 1)) := by
  let g := packet10CenteredHeight ν M
  let j (i : Fin 2) (x : Packet10Site) := a i (packet10LatticeSite x)
  have hb (i : Fin 2) : Summable (fun x => j i x * g x) := by
    simpa [j, g] using schwartz_centeredHeight_summable ν M (a i) 0
  have hshift (i : Fin 2) (e : Packet10Site) : Summable (fun x => j i x * g (x + e)) :=
    schwartz_centeredHeight_summable ν M (a i) e
  have hleft (i : Fin 2) (e : Packet10Site) : Summable (fun x => (j i (x - e) - j i x) * g x) := by
    have ht : Summable (fun x => j i (x - e) * g x) :=
      (Equiv.addRight e).summable_iff.mp (by simpa [Function.comp_def, add_sub_cancel_right] using hshift i e)
    simpa only [sub_mul, Pi.sub_apply] using ht.sub (hb i)
  calc
    _ = (∑' x, (j 0 (x - (1, 0)) - j 0 x) * g x) +
        ∑' x, (j 1 (x - (0, 1)) - j 1 x) * g x := by
      rw [← (hleft 0 (1, 0)).tsum_add (hleft 1 (0, 1))]
      exact tsum_congr (fun x => by rw [hw]; dsimp [g, j]; ring)
    _ = _ := by
      rw [packet10_directionalSummationByParts _ _ _ (hshift 0 _) (hb 0),
        packet10_directionalSummationByParts _ _ _ (hshift 1 _) (hb 1)]
      congr 1
      · exact tsum_congr fun x => by
          dsimp [g, j]
          rw [centeredHeight_east]
          ring
      · let b : Packet10Site → ℝ := fun x => -j 1 (x + (1, 0)) *
            ((if M.val (blackVertex x) = 1 then (1 : ℝ) else 0) - lozengeOrientationDensity ν 1)
        change _ = ∑' x, b x
        rw [← (Equiv.addRight (-(1 : ℤ), (0 : ℤ))).tsum_eq b]
        apply tsum_congr
        intro x
        change j 1 x * (g (x + (0, 1)) - g x) = b (x + (-(1 : ℤ), (0 : ℤ)))
        have he : x + (-(1 : ℤ), (0 : ℤ)) = x - (1, 0) := by
          rcases x with ⟨m, n⟩
          simp [sub_eq_add_neg]
        rw [he]
        dsimp [b, g]
        rw [centeredHeight_north, sub_add_cancel]
        ring

private theorem pairing_eq_centeredCellSum (ν : StationaryErgodicLozengeLaw)
    (M : PlaneHoneycombMatching) (k : ℕ+) (F : 𝓢(Plane, ℝ)) :
    TiltedIsing.testPairing (hmsosDiagonalHeightLaw ν : Measure _) k F (matchingHeight M) =
      ∑' x, packet10CenteredHeight ν M x * heightTestWeight k F x := by
  have hm : Measurable (fun M : PlaneHoneycombMatching => matchingHeight M) :=
    (continuous_pi fun x => hmsosMatchingHeight_continuous x).measurable
  have hmap : (hmsosDiagonalHeightLaw ν : Measure _) = ν.measure.map matchingHeight :=
    ProbabilityMeasure.toMeasure_map _
  unfold TiltedIsing.testPairing
  apply tsum_congr
  intro x
  have hv : Measurable (fun h : Packet10Site → ℤ => (h x : ℝ)) :=
    (measurable_of_countable fun z : ℤ => (z : ℝ)).comp (measurable_pi_apply x)
  rw [hmap, integral_map hm.aemeasurable hv.aestronglyMeasurable,
    coordinateChangeMeanDiagonalLift_lattice, heightTestWeight]
  congr 1
  · unfold packet10CenteredHeight
    ring
  · have heq : heightTestCell k x = {u : Plane |
          (x.1 : ℝ) / ((k : ℕ) : ℝ) ≤ u 0 ∧ u 0 < ((x.1 : ℝ) + 1) / ((k : ℕ) : ℝ) ∧
          (x.2 : ℝ) / ((k : ℕ) : ℝ) ≤ u 1 ∧ u 1 < ((x.2 : ℝ) + 1) / ((k : ℕ) : ℝ)} := by
      ext u
      simp [heightTestCell, heightTestCoordinateCell, zsmul_eq_mul,
        div_eq_mul_inv, Int.cast_add, Int.cast_one]
      tauto
    rw [heq]

/-- The centered height pairing is the edge observable for any Schwartz currents with the cell
divergence and the signed, anchored edge coefficients. -/
theorem packet10_pairing_eq_edgeSource_of_divergence
    (ν : StationaryErgodicLozengeLaw) (M : PlaneHoneycombMatching)
    (k : ℕ+) (F : 𝓢(Plane, ℝ)) (a : EdgeSourceProfiles)
    (j : Fin 2 → 𝓢(Plane, ℝ))
    (hw : ∀ x, heightTestWeight k F x =
      (j 0 (packet10LatticeSite (x - (1, 0))) - j 0 (packet10LatticeSite x)) +
      (j 1 (packet10LatticeSite (x - (0, 1))) - j 1 (packet10LatticeSite x)))
    (hc₀ : ∀ x, smoothEdgeAmplitude a k x 0 = -j 0 (packet10LatticeSite x))
    (hc₁ : ∀ x, smoothEdgeAmplitude a k x 1 = -j 1 (packet10LatticeSite (x + (1, 0))))
    (hc₂ : ∀ x, smoothEdgeAmplitude a k x 2 = 0) :
    TiltedIsing.testPairing (hmsosDiagonalHeightLaw ν : Measure _) k F (matchingHeight M) =
      packet10EdgeSourceObservable ν a k M := by
  rw [pairing_eq_centeredCellSum, packet10_centeredHeightSources_of_divergence ν M j _ hw]
  let B : Packet10Site × Fin 3 → ℝ := fun z => smoothEdgeAmplitude a k z.1 z.2 *
    ((if packet10EdgeSourceIndicators M z.1 z.2 then (1 : ℝ) else 0) -
      lozengeOrientationDensity ν z.2)
  have hB : Summable B := ((smooth_edge_source_equations a (packet10EdgeSourceIndicators M)
    (lozengeOrientationDensity ν)).1 k).of_norm
  change _ = ∑' z, B z
  rw [← (Equiv.prodComm (Fin 3) Packet10Site).tsum_eq B]
  have hswap : Summable (fun z : Fin 3 × Packet10Site => B (z.2, z.1)) :=
    (Equiv.prodComm (Fin 3) Packet10Site).summable_iff.mpr hB
  change _ = ∑' z : Fin 3 × Packet10Site, B (z.2, z.1)
  rw [hswap.tsum_prod, tsum_fintype (fun r : Fin 3 => ∑' x : Packet10Site, B (x, r)),
    Fin.sum_univ_three]
  simp [B, hc₀, hc₁, hc₂, packet10EdgeSourceIndicators]

/-- Translation of a real continuum profile by a fixed displacement. -/
noncomputable def packet10ShiftProfile (f : 𝓢(Plane, ℝ)) (v : Plane) : 𝓢(Plane, ℝ) :=
  f.compSubConstCLM ℝ (-v)

theorem packet10ShiftProfile_apply (f : 𝓢(Plane, ℝ)) (v x : Plane) :
    packet10ShiftProfile f v x = f (x + v) := by
  rw [packet10ShiftProfile, SchwartzMap.compSubConstCLM_apply]
  change f (x - -v) = _
  rw [sub_neg_eq_add]

/-- The fixed lattice shift at scale k preserves all the uniform Schwartz bounds. -/
theorem packet10ShiftProfile_seminorm_le (f : 𝓢(Plane, ℝ)) (v : Plane) (hv : ‖v‖ ≤ 1)
    (p n : ℕ) :
    SchwartzMap.seminorm ℝ p n (packet10ShiftProfile f v) ≤
      (2 : ℝ) ^ p * (SchwartzMap.seminorm ℝ p n f + SchwartzMap.seminorm ℝ 0 n f) := by
  apply SchwartzMap.seminorm_le_bound ℝ p n _ (by positivity)
  intro x
  have hx : ‖x‖ ≤ 2 * max 1 ‖x + v‖ := by
    calc
      ‖x‖ = ‖(x + v) - v‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖x + v‖ + ‖v‖ := norm_sub_le _ _
      _ ≤ 2 * max 1 ‖x + v‖ := by
        linarith [le_max_left (1 : ℝ) ‖x + v‖, le_max_right (1 : ℝ) ‖x + v‖]
  rw [show ⇑(packet10ShiftProfile f v) = fun y => f (y + v) from
    funext (packet10ShiftProfile_apply f v), iteratedFDeriv_comp_add_right]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hx p) (norm_nonneg _)).trans ?_
  rw [mul_pow, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total 1 ‖x + v‖ with h | h
  · rw [max_eq_right h]
    exact (SchwartzMap.le_seminorm ℝ p n f (x + v)).trans (le_add_of_nonneg_right (by positivity))
  · rw [max_eq_left h, one_pow, one_mul]
    exact (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ f n (x + v)).trans
      (le_add_of_nonneg_left (by positivity))

/-- Translation acts on momentum by a unit phase, so it preserves the annular support. -/
theorem packet10ShiftProfile_tsupport_subset (f : 𝓢(Plane, ℝ)) (v : Plane) :
    tsupport (logKernelFourierTransform (packet10ShiftProfile f v)) ⊆
      tsupport (logKernelFourierTransform f) := by
  have he (p : Plane) : logKernelFourierTransform (packet10ShiftProfile f v) p =
      packet10MomentumPhase p v * logKernelFourierTransform f p := by
    simp only [logKernelFourierTransform, packet10ShiftProfile_apply]
    rw [← integral_const_mul, ← integral_add_right_eq_self
      (fun x : Plane => Complex.exp (-↑(inner ℝ p x) * Complex.I) * (f (x + v) : ℂ)) (-v)]
    apply integral_congr_ae
    filter_upwards with x
    rw [add_assoc, neg_add_cancel, add_zero, inner_add_right, inner_neg_right]
    simp only [packet10MomentumPhase, Complex.ofReal_add, Complex.ofReal_neg, neg_add_rev, neg_neg, add_mul,
      Complex.exp_add]
    ring
  rw [funext he]
  exact tsupport_mul_subset_right

private theorem edgeSourcePoint_eq (k : ℕ+) (x : Packet10Site) :
    edgeSourcePoint k x = (((k : ℕ) : ℝ)⁻¹) • packet10LatticeSite x := by
  ext i
  fin_cases i <;> simp [edgeSourcePoint, packet10LatticeSite, referenceLatticePoint,
    finTwoArrowEquiv_symm_apply, div_eq_mul_inv, mul_comm]

private theorem latticeSite_sub_step (x : Packet10Site) (i : Fin 2) :
    packet10LatticeSite (x - packet10Step i) =
      packet10LatticeSite x - EuclideanSpace.single i 1 := by
  ext j
  fin_cases i <;> fin_cases j <;>
    simp [packet10LatticeSite, referenceLatticePoint, finTwoArrowEquiv_symm_apply,
      packet10Step, PiLp.single_apply]

private theorem latticeSite_add_east (x : Packet10Site) :
    packet10LatticeSite (x + (1, 0)) = packet10LatticeSite x + EuclideanSpace.single 0 1 := by
  ext j
  fin_cases j <;> simp [packet10LatticeSite, referenceLatticePoint, finTwoArrowEquiv_symm_apply,
    PiLp.single_apply]

/-- Steps (i)–(iv). Every real annular test is eventually a centered edge-source observable
with the common annulus and the uniform seminorm bounds required. -/
theorem packet10_annularHeightCurrentProfileTransfer
    (F : 𝓢(Plane, ℝ)) {ε R : ℝ} (hε : 0 < ε) (hR : ε < R)
    (hs : tsupport (logKernelFourierTransform F) ⊆ {q : Plane | ε ≤ ‖q‖ ∧ ‖q‖ ≤ R}) :
    ∃ S : ℕ × ℕ → ℝ, ∃ a : EdgeSourceProfiles,
      Packet10UniformAnnularEdgeProfiles ε R S (fun _ : Fin 1 => a) ∧
      ∀ᶠ k : ℕ+ in atTop, ∀ (ν : StationaryErgodicLozengeLaw) (M : PlaneHoneycombMatching),
        TiltedIsing.testPairing (hmsosDiagonalHeightLaw ν : Measure _) k F (matchingHeight M) =
          packet10EdgeSourceObservable ν a k M := by
  have hs' : tsupport (packet10TestSpectrum F) ⊆ {q : Plane | ε ≤ ‖q‖ ∧ ‖q‖ ≤ R} := by
    rw [funext (packet10TestSpectrum_apply F)]
    exact hs
  obtain ⟨δ₀, hδ₀, a₀, ha₀, hb₀⟩ := packet10_annularCurrentProfiles F hε (hε.trans hR) hs' 0
  obtain ⟨δ₁, hδ₁, a₁, ha₁, hb₁⟩ := packet10_annularCurrentProfiles F hε (hε.trans hR) hs' 1
  let δ := min δ₀ δ₁
  let t (k : ℕ+) := (((k : ℕ) : ℝ)⁻¹)
  have ht (k : ℕ+) : 0 < t k := by dsimp [t]; positivity
  have htone (k : ℕ+) : t k ≤ 1 := by
    apply inv_le_one_of_one_le₀
    exact_mod_cast k.pos
  let e : Plane := EuclideanSpace.single 0 1
  have he (k : ℕ+) : ‖t k • e‖ ≤ 1 := by
    simpa [e, norm_smul, Real.norm_eq_abs, abs_of_pos (ht k)] using htone k
  let a : EdgeSourceProfiles := fun k r =>
    if t k ≤ δ then
      if r = 0 then -a₀ (t k)
      else if r = 1 then -packet10ShiftProfile (a₁ (t k)) (t k • e)
      else 0
    else 0
  choose C₀ hC₀ hbound₀ using hb₀
  choose C₁ hC₁ hbound₁ using hb₁
  let S : ℕ × ℕ → ℝ := fun pn =>
    C₀ pn.1 pn.2 + 2 ^ pn.1 * (C₁ pn.1 pn.2 + C₁ 0 pn.2)
  have hS (p n : ℕ) : 0 ≤ S (p, n) := by
    dsimp [S]
    exact add_nonneg (hC₀ p n) (mul_nonneg (by positivity) (add_nonneg (hC₁ p n) (hC₁ 0 n)))
  refine ⟨S, a, ⟨hε, hR, hS, ?_, ?_⟩, ?_⟩
  · intro _ k r
    have hneg (f : 𝓢(Plane, ℝ)) :
        tsupport (logKernelFourierTransform (-f : 𝓢(Plane, ℝ))) =
          tsupport (logKernelFourierTransform f) := by
      have heq (p : Plane) : logKernelFourierTransform (-f : 𝓢(Plane, ℝ)) p =
          -logKernelFourierTransform f p := by
        simp [logKernelFourierTransform, SchwartzMap.neg_apply, integral_neg]
      rw [funext heq]
      simp
    by_cases hk : t k ≤ δ
    · have h₀ := (ha₀ k (hk.trans (min_le_left _ _))).2.2
      have h₁ := (ha₁ k (hk.trans (min_le_right _ _))).2.2
      fin_cases r
      · have ha : a k 0 = -a₀ (t k) := by simp [a, hk]
        change tsupport (logKernelFourierTransform (a k 0)) ⊆ _
        rw [ha, hneg]
        exact h₀
      · have ha : a k 1 = -packet10ShiftProfile (a₁ (t k)) (t k • e) := by simp [a, hk]
        change tsupport (logKernelFourierTransform (a k 1)) ⊆ _
        rw [ha, hneg]
        exact (packet10ShiftProfile_tsupport_subset (a₁ (t k)) (t k • e)).trans h₁
      · simp [a, hk, logKernelFourierTransform]
    · simp [a, hk, logKernelFourierTransform]
  · intro p n _ k r
    by_cases hk : t k ≤ δ
    · have hk₀ : |t k| ≤ δ₀ := by rw [abs_of_pos (ht k)]; exact hk.trans (min_le_left _ _)
      have hk₁ : |t k| ≤ δ₁ := by rw [abs_of_pos (ht k)]; exact hk.trans (min_le_right _ _)
      fin_cases r
      · have ha : a k 0 = -a₀ (t k) := by simp [a, hk]
        change SchwartzMap.seminorm ℝ p n (a k 0) ≤ S (p, n)
        rw [ha, map_neg_eq_map]
        exact (hbound₀ p n _ hk₀).trans
          (le_add_of_nonneg_right (mul_nonneg (by positivity) (add_nonneg (hC₁ _ _) (hC₁ _ _))))
      · have ha : a k 1 = -packet10ShiftProfile (a₁ (t k)) (t k • e) := by simp [a, hk]
        change SchwartzMap.seminorm ℝ p n (a k 1) ≤ S (p, n)
        rw [ha, map_neg_eq_map]
        refine (packet10ShiftProfile_seminorm_le _ _ (he k) p n).trans ?_
        exact (mul_le_mul_of_nonneg_left
          (add_le_add (hbound₁ p n _ hk₁) (hbound₁ 0 n _ hk₁)) (by positivity)).trans
            (le_add_of_nonneg_left (hC₀ p n))
      · have ha : a k 2 = 0 := by simp [a, hk]
        change SchwartzMap.seminorm ℝ p n (a k 2) ≤ S (p, n)
        simpa only [ha, map_zero] using hS p n
    · simp [a, hk, hS]
  · have hkt : Tendsto (fun k : ℕ+ => ((k : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
    have hsmall : ∀ᶠ k in atTop, t k ≤ δ :=
      (tendsto_inv_atTop_zero.comp hkt).eventually (eventually_le_nhds (lt_min hδ₀ hδ₁))
    obtain ⟨k₀, hk₀⟩ := packet10_annularNoAlias_eventually (le_of_lt (hε.trans hR))
    filter_upwards [hsmall, eventually_ge_atTop k₀] with k hk hlarge
    intro ν M
    let U := ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := Plane)
      (Units.mk0 (t k) (ht k).ne')
    let j : Fin 2 → 𝓢(Plane, ℝ) := fun i =>
      (t k) • ((if i = 0 then a₀ (t k) else a₁ (t k)).compCLMOfContinuousLinearEquiv ℝ U)
    have hj (i : Fin 2) (x : Plane) : (j i x : ℂ) =
        packet10InverseMomentum (packet10CurrentSpectrum k F i) x := by
      fin_cases i
      · exact ((ha₀ k (hk.trans (min_le_left _ _))).2.1 x).symm
      · exact ((ha₁ k (hk.trans (min_le_right _ _))).2.1 x).symm
    apply packet10_pairing_eq_edgeSource_of_divergence ν M k F a j
    · intro x
      have hh := packet10InverseCurrent_divergence k F hε (hk₀ k hlarge) hs'
        ((finTwoArrowEquiv ℤ).symm x)
      have hsite : referenceLatticePoint ((finTwoArrowEquiv ℤ).symm x) = packet10LatticeSite x := rfl
      rw [hsite, Equiv.apply_symm_apply, Fin.sum_univ_two] at hh
      have hi0 := latticeSite_sub_step x 0
      have hi1 := latticeSite_sub_step x 1
      rw [← hi0, ← hi1, ← hj, ← hj, ← hj, ← hj, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
        ← Complex.ofReal_add] at hh
      exact (Complex.ofReal_injective hh).symm
    · intro x
      rw [smoothEdgeAmplitude, edgeSourcePoint_eq]
      simp [a, j, hk, U, Units.smul_def, t, mul_neg]
    · intro x
      rw [smoothEdgeAmplitude, edgeSourcePoint_eq]
      simp [a, j, hk, U, Units.smul_def, packet10ShiftProfile_apply, latticeSite_add_east,
        smul_add, e, t, mul_neg]
    · intro x
      simp [smoothEdgeAmplitude, a, hk]

private theorem mem_heightCell_scaled (k : ℕ+) (x : Packet10Site) (u : Plane) :
    u ∈ heightTestCell k x ↔ ∀ i : Fin 2, packet10LatticeSite x i ≤ ((k : ℕ) : ℝ) * u i ∧
      ((k : ℕ) : ℝ) * u i < packet10LatticeSite x i + 1 := by
  have hk : 0 < ((k : ℕ) : ℝ) := by exact_mod_cast k.pos
  simp only [heightTestCell, mem_preimage, Set.mem_pi, mem_univ, true_implies]
  apply forall_congr'
  intro i
  have hcast : packet10LatticeSite x i = ((if i.val = 0 then x.1 else x.2 : ℤ) : ℝ) := by
    fin_cases i <;> rfl
  simp only [heightTestCoordinateCell, mem_Ico, zsmul_eq_mul, Int.cast_add, Int.cast_one, hcast]
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_iff₀ hk, lt_div_iff₀ hk,
    mul_comm (u i)]

private theorem heightCell_measurable (k : ℕ+) (x : Packet10Site) :
    MeasurableSet (heightTestCell k x) := by
  rw [show heightTestCell k x =
      ⋂ i : Fin 2, {u : Plane | ((k : ℕ) : ℝ) * u i ∈
        Ico (packet10LatticeSite x i) (packet10LatticeSite x i + 1)} by
    ext u
    simp only [mem_heightCell_scaled, mem_iInter, mem_ofPred_eq, mem_Ico]]
  exact MeasurableSet.iInter fun i => measurableSet_Ico.preimage (by fun_prop)

private theorem heightCell_disjoint (k : ℕ+) :
    Pairwise (fun x y => Disjoint (heightTestCell k x) (heightTestCell k y)) := by
  intro x y hxy
  apply Set.disjoint_left.mpr
  intro u hx hy
  apply hxy
  have H (i : Fin 2) :
      (finTwoArrowEquiv ℤ).symm x i = (finTwoArrowEquiv ℤ).symm y i := by
    have h₁ := (mem_heightCell_scaled k x u).mp hx i
    have h₂ := (mem_heightCell_scaled k y u).mp hy i
    let m := (finTwoArrowEquiv ℤ).symm x i
    let n := (finTwoArrowEquiv ℤ).symm y i
    change (m : ℝ) ≤ _ ∧ _ < (m : ℝ) + 1 at h₁
    change (n : ℝ) ≤ _ ∧ _ < (n : ℝ) + 1 at h₂
    by_contra hh
    rcases lt_or_gt_of_ne hh with hm | hn
    · have hmn : (m : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : m + 1 ≤ n)
      linarith [h₁.2, h₂.1]
    · have hnm : (n : ℝ) + 1 ≤ m := by exact_mod_cast (by omega : n + 1 ≤ m)
      linarith [h₂.2, h₁.1]
  exact (finTwoArrowEquiv ℤ).symm.injective (funext H)

private theorem integral_norm_coordinate_mul (F : 𝓢(Plane, ℝ)) (i : Fin 2) :
    Integrable (fun u : Plane => |u i| * ‖F u‖) := by
  let c := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) i
  let b : 𝓢(Plane, ℝ) := SchwartzMap.smulLeftCLM ℝ c F
  have h : Integrable (fun u : Plane => ‖b u‖) volume := b.integrable.norm
  refine h.congr ?_
  filter_upwards with u
  rw [show b u = c u • F u from SchwartzMap.smulLeftCLM_apply_apply c.hasTemperateGrowth F u,
    norm_smul, Real.norm_eq_abs]
  rfl

/-- The cell pairing is absolutely summable against any lattice function of linear growth. -/
theorem packet10_heightWeights_summable_of_linearGrowth (k : ℕ+) (F : 𝓢(Plane, ℝ))
    (g : Packet10Site → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hg : ∀ x, |g x| ≤ C * (|(x.1 : ℝ)| + |(x.2 : ℝ)|)) :
    Summable (fun x => g x * heightTestWeight k F x) := by
  let a : ℝ := ((k : ℕ) : ℝ)
  have ha : 0 < a := by dsimp [a]; exact_mod_cast k.pos
  let G (u : Plane) := C * ((a * (|u 0| + |u 1|) + 2) * ‖F u‖)
  have hiG : Integrable G := by
    have hi := (((integral_norm_coordinate_mul F 0).add (integral_norm_coordinate_mul F 1)).const_mul a
      |>.add (F.integrable.norm.const_mul 2)).const_mul C
    refine hi.congr ?_
    filter_upwards with u
    change C * (a * (|u 0| * ‖F u‖ + |u 1| * ‖F u‖) + 2 * ‖F u‖) = G u
    unfold G
    ring
  have hsum := hasSum_integral_iUnion (heightCell_measurable k) (heightCell_disjoint k)
    (hiG.integrableOn (s := ⋃ x, heightTestCell k x))
  apply Summable.of_norm_bounded hsum.summable
  intro x
  rw [norm_mul, Real.norm_eq_abs, heightTestWeight]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (abs_nonneg _)).trans ?_
  rw [← integral_const_mul]
  apply integral_mono_ae (F.integrable.norm.integrableOn.const_mul _) hiG.integrableOn
  filter_upwards [ae_restrict_mem (heightCell_measurable k x)] with u hu
  have hc (i : Fin 2) : |packet10LatticeSite x i| ≤ a * |u i| + 1 := by
    have hh := (mem_heightCell_scaled k x u).mp hu i
    change packet10LatticeSite x i ≤ a * u i ∧ a * u i < packet10LatticeSite x i + 1 at hh
    have hup := mul_le_mul_of_nonneg_left (le_abs_self (u i)) ha.le
    have hlo := mul_le_mul_of_nonneg_left (neg_abs_le (u i)) ha.le
    apply abs_le.mpr
    constructor <;> linarith [hh.1, hh.2]
  have hx : |(x.1 : ℝ)| + |(x.2 : ℝ)| ≤ a * (|u 0| + |u 1|) + 2 := by
    have h₀ := hc 0
    have h₁ := hc 1
    change |(x.1 : ℝ)| ≤ _ at h₀
    change |(x.2 : ℝ)| ≤ _ at h₁
    linarith
  change |g x| * ‖F u‖ ≤ G u
  calc
    _ ≤ (C * (a * (|u 0| + |u 1|) + 2)) * ‖F u‖ :=
      mul_le_mul_of_nonneg_right ((hg x).trans (mul_le_mul_of_nonneg_left hx hC)) (norm_nonneg _)
    _ = _ := by unfold G; ring

/-- For a linearly growing height function, a finite real linear combination of Schwartz tests
pairs as the same linear combination of the scalar pairings. -/
theorem packet10_heightWeights_sum_smul_of_linearGrowth {ι : Type*} [Fintype ι] (k : ℕ+)
    (F : ι → 𝓢(Plane, ℝ)) (t : ι → ℝ) (g : Packet10Site → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hg : ∀ x, |g x| ≤ C * (|(x.1 : ℝ)| + |(x.2 : ℝ)|)) :
    (∑' x, g x * heightTestWeight k (⇑(∑ i, t i • F i : 𝓢(Plane, ℝ))) x) =
      ∑ i, t i * (∑' x, g x * heightTestWeight k (F i) x) := by
  classical
  have he (x : Packet10Site) :
      heightTestWeight k (⇑(∑ i, t i • F i : 𝓢(Plane, ℝ))) x =
        ∑ i, t i * heightTestWeight k (F i) x := by
    unfold heightTestWeight
    simp only [SchwartzMap.sum_apply, SchwartzMap.smul_apply, smul_eq_mul]
    rw [integral_finsetSum _ (fun i _ => ((F i).integrable.integrableOn).const_mul (t i))]
    simp only [integral_const_mul]
  simp_rw [he, Finset.mul_sum, mul_left_comm (g _)]
  rw [Summable.tsum_finsetSum (fun i _ =>
    (packet10_heightWeights_summable_of_linearGrowth k (F i) g C hC hg).mul_left (t i))]
  simp only [tsum_mul_left]

/-- Frozen pairings are linear in the Schwartz tests on every matching-height realization. -/
theorem packet10_testPairing_sum_smul_matching {ι : Type*} [Fintype ι]
    (ν : StationaryErgodicLozengeLaw) (M : PlaneHoneycombMatching) (k : ℕ+)
    (F : ι → 𝓢(Plane, ℝ)) (t : ι → ℝ) :
    TiltedIsing.testPairing (hmsosDiagonalHeightLaw ν : Measure _) k
      (⇑(∑ i, t i • F i : 𝓢(Plane, ℝ))) (matchingHeight M) =
      ∑ i, t i * TiltedIsing.testPairing (hmsosDiagonalHeightLaw ν : Measure _) k
        (F i) (matchingHeight M) := by
  obtain ⟨C, hC, hg⟩ := centeredHeight_growth ν M
  simp_rw [pairing_eq_centeredCellSum]
  exact packet10_heightWeights_sum_smul_of_linearGrowth k F t
    (packet10CenteredHeight ν M) C hC hg

end TiltedIsing.Impl.RG.Weak51
