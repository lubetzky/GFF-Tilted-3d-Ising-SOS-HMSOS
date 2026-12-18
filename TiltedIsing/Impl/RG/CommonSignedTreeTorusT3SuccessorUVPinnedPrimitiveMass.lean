-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorPinnedUVPairWindow
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorPinnedUVOutgoing
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitShortSupportLine
import TiltedIsing.Impl.Interface.InterfaceMarkedGasSelectionProduct
import Mathlib.Tactic

/-! # The outgoing root profile before summing the UV primitives -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51
open scoped Classical ENNReal

local notation "Q[" T "]" => (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T

local notation "Pt" => ℤ × ℤ

private def pinnedPrimitiveEquiv (p : Fin 4 → Pt) :
    (Fin 3 → Pt) ≃ (Fin 3 → Pt) where
  toFun x := ![x 0-p 1, p 2-x 1, x 2-p 3]
  invFun d := ![d 0+p 1, p 2-d 1, d 2+p 3]
  left_inv x := by funext i; fin_cases i <;> simp
  right_inv d := by funext i; fin_cases i <;> simp

/-- With the original primitive fixed, retain the first outgoing leg as
a profile at the pinned root. The other three legs use their full spatial
mass. The span of the two surviving primitive slots pays the relative
jet weight. -/
theorem physicalT3_uvPinnedPrimitive_mass_le
    (κ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s)
    (p : Fin 4 → Pt) (f : Pt → ℝ) (hf : ∀ z, 0 ≤ f z) :
    let a := κ * Real.sqrt s
    let g (z : Pt) := firstIntegrationSpatialWeight a z * f z
    Summable g →
    let row (x : Fin 3 → Pt) := jetPositionWeight κ s ![0,x 0] *
      (f (p 0) * f (x 0-p 1) * f (p 2-x 1) * f (x 2-p 3))
    Summable row ∧ (∑' x, row x) ≤
      firstIntegrationSpatialWeight a (p 1-p 0) * g (p 0) * (∑' z, g z)^3 := by
  intro a g hg row
  let e := pinnedPrimitiveEquiv p
  let C := firstIntegrationSpatialWeight a (p 1-p 0) * g (p 0)
  have ha : 0 ≤ a := mul_nonneg hκ (Real.sqrt_nonneg _)
  have hg₀ (z : Pt) : 0 ≤ g z := mul_nonneg (Real.exp_nonneg _) (hf z)
  have hpos (z : Pt) : 1 ≤ firstIntegrationSpatialWeight a z :=
    Real.one_le_exp (mul_nonneg ha (Real.sqrt_nonneg _))
  have hpoint (x : Fin 3 → Pt) : row x ≤ C * ∏ i, g (e x i) := by
    let d := e x
    have hx : x 0 = (p 0 + d 0) + (p 1-p 0) := by
      change _ = (p 0 + (x 0-p 1)) + (p 1-p 0)
      abel
    let w := firstIntegrationSpatialWeight a
    have hweight : jetPositionWeight κ s ![0,x 0] ≤ w (p 1-p 0) * w (p 0) *
        (w (d 0) * w (d 1) * w (d 2)) := by
      refine (pinnedPairWeight_le κ s hκ hs _).trans ?_
      have H : w (x 0) ≤ w (p 0) * w (d 0) * w (p 1-p 0) := by
        rw [hx]
        exact (firstIntegrationSpatialWeight_add_le a ha _ _).trans
          (mul_le_mul_of_nonneg_right (firstIntegrationSpatialWeight_add_le a ha _ _) (Real.exp_nonneg _))
      refine H.trans ?_
      calc
        _ ≤ w (p 0) * w (d 0) * w (p 1-p 0) * (w (d 1) * w (d 2)) :=
          le_mul_of_one_le_right (mul_nonneg (mul_nonneg (Real.exp_nonneg _)
              (Real.exp_nonneg _)) (Real.exp_nonneg _))
            (one_le_mul_of_one_le_of_one_le (hpos _) (hpos _))
        _ = _ := by ring
    change jetPositionWeight κ s ![0,x 0] * (f (p 0) * f (d 0) * f (d 1) * f (d 2)) ≤ _
    refine (mul_le_mul_of_nonneg_right hweight
      (mul_nonneg (mul_nonneg (mul_nonneg (hf _) (hf _)) (hf _)) (hf _))).trans_eq ?_
    simp only [Fin.prod_univ_three, C, g, w, d]
    ring
  obtain ⟨hprod, hmass⟩ := Interface.interfaceGas_tsum_finPi_prod 3 (fun _ => Pt)
    (fun _ => g) (fun _ => hg.congr fun z => (Real.norm_of_nonneg (hg₀ z)).symm)
  have hgprod : Summable (fun x : Fin 3 → Pt => ∏ i, g (x i)) :=
    hprod.congr fun x => Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => hg₀ (x i))
  have hdom : Summable (fun x => C * ∏ i, g (e x i)) := (e.summable_iff.mpr hgprod).mul_left C
  have hrow (x : Fin 3 → Pt) : 0 ≤ row x := by
    exact mul_nonneg (Real.exp_nonneg _)
      (mul_nonneg (mul_nonneg (mul_nonneg (hf _) (hf _)) (hf _)) (hf _))
  have hsum := hdom.of_nonneg_of_le hrow hpoint
  refine ⟨hsum, (hsum.tsum_le_tsum hpoint hdom).trans_eq ?_⟩
  rw [tsum_mul_left, e.tsum_eq (fun x : Fin 3 → Pt => ∏ i, g (x i))]
  simp only [hmass, Finset.prod_const, Finset.card_univ, Fintype.card_fin, C]

/-- The four actual zero-image UV site lines retain the first black
profile at the pinned root. The signed amplitude may contain the short
cofactor change and a complete or restricted upper pair. -/
theorem physicalT3_uvPinnedPrimitive_zeroImage_mass_le_of_factorBound
    (T : RGTorusShape) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (r : ℝ) (hr : r ≠ 0)
    (κ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s)
    (p : Fin 4 → Pt) (A : (Fin 3 → Pt) → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ x, ‖A x‖ ≤ M) :
    let a := κ * Real.sqrt s
    let f := firstIntegrationExternalKernel cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.val) 0
    let g (z : Pt) := firstIntegrationSpatialWeight a z * ‖f z‖
    Summable g →
    let c : Fin 4 → Fin 2 := ![1,0,1,0]
    let z (x : Fin 3 → Pt) : Fin 4 → Pt := ![0,x 0,x 1,x 2]
    let row (x : Fin 3 → Pt) := A x * ∏ i, physicalT3OuterSiteLine (T := T) cut y r (c i)
      (torusFirstStepModeCoordinates.symm (p i)) (torusFirstStepModeCoordinates.symm (z x i)) 0
    let mass x := jetPositionWeight κ s ![0,x 0] * ‖row x‖
    Summable mass ∧ (∑' x, mass x) ≤
      M * (firstIntegrationSpatialWeight a (p 1-p 0) * g (p 0) * (∑' z, g z)^3) := by
  intro a f g hg c z row mass
  let rB := r / Real.sqrt cut.cutoff.d.val
  let rW := r * Real.sqrt cut.cutoff.d.val
  let fB := ‖physicalT3OuterOutgoingSiteUnit T y rB rW true‖ * |rB|
  let fW := ‖physicalT3OuterOutgoingSiteUnit T y rB rW false‖ * |rW|
  have hd : 0 < Real.sqrt cut.cutoff.d.val := Real.sqrt_pos.mpr cut.cutoff.d.property
  have hu : fB * fW = 1 :=
    physicalT3_outerOutgoing_colourPair_norm T y (div_ne_zero hr hd.ne') (mul_ne_zero hr hd.ne')
  let sprod (x : Fin 3 → Pt) := ‖f (p 0)‖ * ‖f (x 0-p 1)‖ * ‖f (p 2-x 1)‖ * ‖f (x 2-p 3)‖
  let P (x : Fin 3 → Pt) := jetPositionWeight κ s ![0,x 0] * sprod x
  have hline (x : Fin 3 → Pt) : ‖row x‖ = ‖A x‖ * sprod x := by
    simp only [row, norm_mul, norm_prod]
    congr 1
    simp only [Fin.prod_univ_four, zeroImageLine_norm]
    change fW * ‖f (p 0 - 0)‖ * (fB * ‖f (x 0-p 1)‖) *
      (fW * ‖f (p 2-x 1)‖) * (fB * ‖f (x 2-p 3)‖) = _
    rw [sub_zero]
    calc
      _ = (fB*fW)^2 * sprod x := by dsimp only [sprod]; ring
      _ = _ := by rw [hu, one_pow, one_mul]
  have hdom (x : Fin 3 → Pt) : mass x ≤ M * P x := by
    change jetPositionWeight κ s ![0,x 0] * ‖row x‖ ≤ M * P x
    rw [hline, show M * P x = jetPositionWeight κ s ![0,x 0] * (M * sprod x) by
      dsimp only [P]; ring]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hA x) (by dsimp only [sprod]; positivity)) (Real.exp_nonneg _)
  obtain ⟨hP, hbound⟩ := physicalT3_uvPinnedPrimitive_mass_le κ s hκ hs p (fun z => ‖f z‖)
    (fun _ => norm_nonneg _) hg
  have hPm : Summable (fun x => M * P x) := hP.mul_left M
  have hmass := hPm.of_nonneg_of_le (fun x =>
    mul_nonneg (Real.exp_nonneg _) (norm_nonneg (row x))) hdom
  refine ⟨hmass, (hmass.tsum_le_tsum hdom hPm).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hbound hM

/-- A rooted endpoint budget sums the pinned outgoing profile over the
original torus primitives. The profile already sums its signed-image
majorant over the quotient fibres and costs one spatial line mass. -/
theorem physicalT3_uvPrimitiveRootProfile_sum_le
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)}
    (activity : TorusFirstTreesInput T J → ℝ≥0∞) (v B : ℝ≥0∞)
    (g : Pt → ℝ) (hg₀ : ∀ z, 0 ≤ g z) (hg : Summable g)
    (root : QuotientHexVertex (rgPeriodLattice T.basis))
    (hB : ∀ q, (∑' p, if q ∈ torusFirstTreesInputSupport p then
        activity p * TiltedIsing.Impl.rootedTreeExpWeight v (torusFirstTreesInputSupport p) else 0) ≤ B) :
    (∑' p, (activity p * TiltedIsing.Impl.rootedTreeExpWeight v (torusFirstTreesInputSupport p)) *
        ∑ q ∈ torusFirstTreesInputSupport p, vacuumShortSupportLine T g root q) ≤
      B * ENNReal.ofReal (4 * ∑' z, g z) := by
  classical
  let W (p : TorusFirstTreesInput T J) :=
    activity p * TiltedIsing.Impl.rootedTreeExpWeight v (torusFirstTreesInputSupport p)
  let L := vacuumShortSupportLine T g root
  have hp (p : TorusFirstTreesInput T J) :
      W p * (∑ q ∈ torusFirstTreesInputSupport p, L q) =
        ∑' q, if q ∈ torusFirstTreesInputSupport p then L q * W p else 0 := by
    rw [tsum_fintype, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hq (q : QuotientHexVertex (rgPeriodLattice T.basis)) :
      (∑' p, if q ∈ torusFirstTreesInputSupport p then L q * W p else 0) ≤ L q * B := by
    have he (p : TorusFirstTreesInput T J) :
        (if q ∈ torusFirstTreesInputSupport p then L q * W p else 0) =
          L q * (if q ∈ torusFirstTreesInputSupport p then W p else 0) := by
      split <;> simp_all
    simp_rw [he, ENNReal.tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (hB q) bot_le
  change (∑' p, W p * ∑ q ∈ torusFirstTreesInputSupport p, L q) ≤ _
  simp_rw [hp]
  rw [ENNReal.tsum_comm]
  calc
    _ ≤ ∑' q, L q * B := ENNReal.tsum_le_tsum hq
    _ = (∑' q, L q) * B := ENNReal.tsum_mul_right
    _ ≤ _ := by
      rw [mul_comm B]
      exact mul_le_mul_of_nonneg_right (vacuumShortSupportLine_row_le T g hg₀ hg root) bot_le

/-- For one fixed lifted UV primitive the paired short marked row
keeps a summable profile at the exterior root. The same estimate applies
to an internal receiving window and its complement, since the norm of
each is paid by the paired shell bound. -/
theorem physicalT3_pinnedUVPairWindow_fixedPrimitive_mass_le_of_patchBound
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (V : JetKernel (movingNativeChart O).shell.p) (cut : TorusFirstStepCutoff) (r : ℝ) (hr : r ≠ 0)
    {κ c₁ cΓ : ℝ} (hκ : 0 ≤ κ) (hc₁ : 0 ≤ c₁)
    (hd : ∀ i, ‖physicalTorusUVJetFactor G S O 0 i - 1‖ ≤ 1/2)
    (hm : jetWickAdaptedRadius (physicalNativeShellChart (movingNativeChart O)) 0 < Real.pi)
    (hg : SourceRGShellBounds (physicalNativeShellChart (movingNativeChart O)) 0 κ c₁ cΓ
      (PhysicalT2BulkHistory.shells (movingNativeChart O) V 0))
    (p : Fin 4 → Pt) (W : (Fin 3 → Pt) → Fin 2 → Fin 2 → Finset (Q[T] × Q[T]))
    (test : Pt → ℂ) (B B₀ sign : ℂ) (η : ℝ) {M L : ℝ}
    (hM : 0 ≤ M) (hL : 0 ≤ L) (htest : ∀ x, ‖test x‖ ≤ L)
    (hB : ‖B - B₀‖ ≤ Real.exp (-η * Real.sqrt (3 * vacuumTreeSystole T / 4)) * M) :
    let s := infraredScale (physicalNativeShellChart (movingNativeChart O)).shell 0
    let a := κ * Real.sqrt s
    let f := firstIntegrationExternalKernel cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.val) 0
    let g (z : Pt) := firstIntegrationSpatialWeight a z * ‖f z‖
    Summable g →
    let c : Fin 4 → Fin 2 := ![1,0,1,0]
    let z (x : Fin 3 → Pt) : Fin 4 → Pt := ![0,x 0,x 1,x 2]
    let row (x : Fin 3 → Pt) :=
      (sign * (Nat.factorial 4 : ℂ) * (B - B₀) *
        physicalT3PinnedUVInternalPair G S O V (x 1) (x 2) (W x) * test (x 0)) *
      ∏ i, physicalT3OuterSiteLine (T := T) cut G.twist r (c i)
        (torusFirstStepModeCoordinates.symm (p i)) (torusFirstStepModeCoordinates.symm (z x i)) 0
    let mass x := jetPositionWeight κ s ![0,x 0] * ‖row x‖
    Summable mass ∧ (∑' x, mass x) ≤
      Real.exp (-η * Real.sqrt (3 * vacuumTreeSystole T / 4)) *
        (‖sign‖ * (Nat.factorial 4 : ℝ) * M * (16 * (c₁ / s)) * L *
          (firstIntegrationSpatialWeight a (p 1 - p 0) * g (p 0) * (∑' z, g z) ^ 3)) := by
  intro s a f g hsum c z row mass
  let δ := Real.exp (-η * Real.sqrt (3 * vacuumTreeSystole T / 4))
  let H := 16 * (c₁ / s)
  let C := ‖sign‖ * (Nat.factorial 4 : ℝ) * (δ * M) * H * L
  let amp (x : Fin 3 → Pt) := sign * (Nat.factorial 4 : ℂ) * (B - B₀) *
    physicalT3PinnedUVInternalPair G S O V (x 1) (x 2) (W x) * test (x 0)
  have hs : 0 ≤ s := div_nonneg (physicalNativeShellChart (movingNativeChart O)).shell.dStar.property.le
    (by positivity)
  have hH : 0 ≤ H := mul_nonneg (by norm_num) (div_nonneg hc₁ hs)
  have hC : 0 ≤ C := mul_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (by positivity))
      (mul_nonneg (Real.exp_nonneg _) hM)) hH) hL
  have hamp (x : Fin 3 → Pt) : ‖amp x‖ ≤ C := by
    have hp : ‖physicalT3PinnedUVInternalPair G S O V (x 1) (x 2) (W x)‖ ≤ H :=
      physicalT3_pinnedUVInternalPair_norm_le_of_shellBounds G S O V _ _ _ hκ hc₁ hd hm hg
    simp only [amp, C, norm_mul, Complex.norm_natCast]
    exact mul_le_mul
      (mul_le_mul (mul_le_mul_of_nonneg_left hB (by positivity)) hp (norm_nonneg _)
        (by dsimp only [δ]; positivity))
      (htest _) (norm_nonneg _) (mul_nonneg (by dsimp only [δ]; positivity) hH)
  obtain ⟨hS, hmass⟩ := physicalT3_uvPinnedPrimitive_zeroImage_mass_le_of_factorBound T cut G.twist r hr
    κ s hκ hs p amp hC hamp hsum
  refine ⟨hS, hmass.trans_eq ?_⟩
  dsimp only [C, H, δ]
  ring

end TiltedIsing.Impl.RG.Packet3
