-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPinnedPrimitiveMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitGeometry
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitPath
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorPinnedUVOutgoing
import Mathlib.Tactic

/-! # Long outgoing UV rows on a fixed lifted primitive -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51

local notation "Pt" => ℤ × ℤ

/-- The upper jet weight uses distances in mode coordinates. The internal
UV support tree pays the span of the two surviving primitive slots in
these coordinates as well. -/
theorem physicalT3_uvPrimitiveSlotSpan_le_connectingLength
    (P : TorusFirstTreesPlanarInput) (x y : ↥(P.support : Set HexVertex)) :
    firstIntegrationLatticeLength
      (torusFirstStepModeCoordinates x.val.1 - torusFirstStepModeCoordinates y.val.1) ≤
        vacuumInputConnectingLength P := by
  have he : firstIntegrationLatticeLength
      (torusFirstStepModeCoordinates x.val.1 - torusFirstStepModeCoordinates y.val.1) =
        dist (jetShellSite x.val.1) (jetShellSite y.val.1) := by
    rw [← map_sub, vacuumTree_distance_eq]
    simp [firstIntegrationLatticeLength, torusFirstStepModeCoordinates, momentumNorm,
      rgIntegerDisplacement, pow_two]
    congr 1
    ring
  rw [he]
  exact vacuumInputConnectingLength_dist_le P x y

/-- At fixed primitive and pinned black output, the long UV part of the
four ordered outgoing lines pays a spare spatial rate with one internal
support tree and the actual line displacements. The amplitude can keep
either side's unmodified BBF factor and its own upper contraction. The
result uses one profile at the pinned root and only three free line sums. -/
theorem physicalT3_uvPinnedPrimitive_long_mass_le_of_factorBound
    (T : RGTorusShape) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (r : ℝ) (hr : r ≠ 0)
    (κ s c : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s) (hc : 0 ≤ c)
    (P : TorusFirstTreesPlanarInput) (v : Fin 4 → ↥(P.support : Set HexVertex))
    (A : (Fin 3 → Pt) → ℂ) {M : ℝ} (hM : 0 ≤ M) (hA : ∀ x, ‖A x‖ ≤ M) :
    let p (i : Fin 4) := torusFirstStepModeCoordinates (v i).val.1
    let f := firstIntegrationExternalKernel cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.val) 0
    let g (z : Pt) := firstIntegrationSpatialWeight ((κ+c) * Real.sqrt s) z * ‖f z‖
    Summable g →
    let colour : Fin 4 → Fin 2 := ![1,0,1,0]
    let z (x : Fin 3 → Pt) : Fin 4 → Pt := ![0,x 0,x 1,x 2]
    let d (x : Fin 3 → Pt) : Fin 4 → Pt := ![p 0,x 0-p 1,p 2-x 1,x 2-p 3]
    let L (x : Fin 3 → Pt) :=
      vacuumInputConnectingLength P + ∑ i, firstIntegrationLatticeLength (d x i)
    let I := {x : Fin 3 → Pt // vacuumTreeSystole T / 4 ≤ L x}
    let row (x : I) := A x.val * ∏ i, physicalT3OuterSiteLine (T := T) cut y r (colour i)
      (torusFirstStepModeCoordinates.symm (p i)) (torusFirstStepModeCoordinates.symm (z x.val i)) 0
    let mass (x : I) := jetPositionWeight κ s ![0,x.val 0] * ‖row x‖
    Summable mass ∧ (∑' x, mass x) ≤
      Real.exp (-c * Real.sqrt (s * (vacuumTreeSystole T / 4))) *
        (M * Real.exp ((κ+c) * Real.sqrt (s * vacuumInputConnectingLength P)) *
          g (p 0) * (∑' z, g z)^3) := by
  intro p f g hg colour z d L I row mass
  let a := κ * Real.sqrt s
  let u := vacuumInputConnectingLength P
  let l := vacuumTreeSystole T / 4
  let δ := Real.exp (-c * Real.sqrt (s*l))
  let f' (z : Pt) := firstIntegrationSpatialWeight (c * Real.sqrt s) z * ‖f z‖
  have hf' (z : Pt) : 0 ≤ f' z := mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  have hweights (z : Pt) : firstIntegrationSpatialWeight a z * f' z = g z := by
    unfold f' g a firstIntegrationSpatialWeight
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  obtain ⟨hsum, hbound⟩ := physicalT3_uvPinnedPrimitive_mass_le κ s hκ hs p f' hf'
    (hg.congr fun z => (hweights z).symm)
  let major (x : Fin 3 → Pt) := jetPositionWeight κ s ![0,x 0] * ∏ i, f' (d x i)
  have hmajorEq : major = fun x =>
      jetPositionWeight κ s ![0,x 0] * (f' (p 0) * f' (x 0-p 1) * f' (p 2-x 1) * f' (x 2-p 3)) := by
    funext x
    rw [show major x = jetPositionWeight κ s ![0,x 0] * ∏ i, f' (d x i) from rfl,
      Fin.prod_univ_four]
    change _ * (f' (p 0) * f' (x 0-p 1) * f' (p 2-x 1) * f' (x 2-p 3)) = _
    rfl
  have hsum' : Summable major := hmajorEq ▸ hsum
  have hbound' : (∑' x, major x) ≤
      firstIntegrationSpatialWeight a (p 1-p 0) * g (p 0) * (∑' z, g z)^3 := by
    rw [hmajorEq]
    simpa only [← hweights] using hbound
  have hmajor (x : Fin 3 → Pt) : 0 ≤ major x :=
    mul_nonneg (Real.exp_nonneg _) (Finset.prod_nonneg fun i _ => hf' (d x i))
  let rB := r / Real.sqrt cut.cutoff.d.val
  let rW := r * Real.sqrt cut.cutoff.d.val
  let fB := ‖physicalT3OuterOutgoingSiteUnit T y rB rW true‖ * |rB|
  let fW := ‖physicalT3OuterOutgoingSiteUnit T y rB rW false‖ * |rW|
  have hd := Real.sqrt_pos.mpr cut.cutoff.d.property
  have hu : fB * fW = 1 :=
    physicalT3_outerOutgoing_colourPair_norm T y (div_ne_zero hr hd.ne') (mul_ne_zero hr hd.ne')
  have hline (x : I) : ‖row x‖ = ‖A x.val‖ * ∏ i, ‖f (d x.val i)‖ := by
    simp only [row, norm_mul, norm_prod]
    congr 1
    simp only [Fin.prod_univ_four, zeroImageLine_norm]
    change fW * ‖f (p 0 - 0)‖ * (fB * ‖f (d x.val 1)‖) *
      (fW * ‖f (d x.val 2)‖) * (fB * ‖f (d x.val 3)‖) = _
    rw [sub_zero]
    calc
      _ = (fB*fW)^2 * (‖f (d x.val 0)‖ * ‖f (d x.val 1)‖ *
            ‖f (d x.val 2)‖ * ‖f (d x.val 3)‖) := by
          change _ = (fB*fW)^2 * (‖f (p 0)‖ * _ * _ * _)
          ring
      _ = _ := by rw [hu, one_pow, one_mul]
  have hreserve (x : I) :
      1 ≤ (δ * Real.exp (c * Real.sqrt (s*u))) *
        ∏ i, firstIntegrationSpatialWeight (c * Real.sqrt s) (d x.val i) := by
    let t : Option (Fin 4) → ℝ := fun i => i.elim u (fun j => firstIntegrationLatticeLength (d x.val j))
    have ht (i : Option (Fin 4)) : 0 ≤ t i := by
      cases i with
      | none => exact vacuumInputConnectingLength_nonneg P
      | some i => exact momentumNorm_nonneg _
    have hlen : l ≤ ∑ i, t i := by
      rw [Fintype.sum_option]
      exact x.property
    have h := finiteVolumeWinding_sqrt_length_le Finset.univ s t (fun _ => s) hs
      (fun i _ => ht i) (fun _ _ => le_rfl) l hlen
    rw [Fintype.sum_option] at h
    have he : (∏ i, firstIntegrationSpatialWeight (c * Real.sqrt s) (d x.val i)) =
        Real.exp (c * ∑ i, Real.sqrt (s * firstIntegrationLatticeLength (d x.val i))) := by
      rw [Finset.mul_sum, Real.exp_sum]
      apply Finset.prod_congr rfl
      intro i _
      rw [firstIntegrationSpatialWeight, Real.sqrt_mul hs, mul_assoc]
      rfl
    rw [he, ← Real.exp_add, ← Real.exp_add]
    apply Real.one_le_exp
    have h' := mul_le_mul_of_nonneg_left h hc
    change c * Real.sqrt (s*l) ≤ c * (Real.sqrt (s*u) +
      ∑ i, Real.sqrt (s * firstIntegrationLatticeLength (d x.val i))) at h'
    linarith only [h']
  let C := δ * Real.exp (c * Real.sqrt (s*u)) * M
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) hM
  have hdom (x : I) : mass x ≤ C * major x.val := by
    change jetPositionWeight κ s ![0,x.val 0] * ‖row x‖ ≤ _
    rw [hline]
    have hfprod : 0 ≤ ∏ i, ‖f (d x.val i)‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
    have hJ : 0 ≤ jetPositionWeight κ s ![0,x.val 0] := Real.exp_nonneg _
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hA x.val) hfprod) hJ).trans ?_
    calc
      _ ≤ (jetPositionWeight κ s ![0,x.val 0] * (M * ∏ i, ‖f (d x.val i)‖)) *
          ((δ * Real.exp (c * Real.sqrt (s*u))) *
            ∏ i, firstIntegrationSpatialWeight (c * Real.sqrt s) (d x.val i)) :=
        le_mul_of_one_le_right (mul_nonneg hJ (mul_nonneg hM hfprod)) (hreserve x)
      _ = _ := by
        simp only [C, major, f', Finset.prod_mul_distrib]
        ring
  have hinj : Function.Injective (fun x : I => x.val) := Subtype.val_injective
  have hS : Summable (fun x : I => C * major x.val) := (hsum'.comp_injective hinj).mul_left C
  have hmass := hS.of_nonneg_of_le
    (fun x => mul_nonneg (Real.exp_nonneg _) (norm_nonneg (row x))) hdom
  have hspan : firstIntegrationSpatialWeight a (p 1-p 0) ≤
      Real.exp (κ * Real.sqrt (s*u)) := by
    unfold a firstIntegrationSpatialWeight
    rw [mul_assoc, ← Real.sqrt_mul hs]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
        (physicalT3_uvPrimitiveSlotSpan_le_connectingLength P (v 1) (v 0)) hs)) hκ)
  have hg₀ (z : Pt) : 0 ≤ g z := mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  refine ⟨hmass, (hmass.tsum_le_tsum hdom hS).trans ?_⟩
  rw [tsum_mul_left]
  calc
    _ ≤ C * (firstIntegrationSpatialWeight a (p 1-p 0) * g (p 0) * (∑' z, g z)^3) :=
      mul_le_mul_of_nonneg_left
        ((tsum_comp_le_tsum_of_inj hsum' hmajor hinj).trans hbound') hC
    _ ≤ C * (Real.exp (κ * Real.sqrt (s*u)) * g (p 0) * (∑' z, g z)^3) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hspan (hg₀ _))
          (pow_nonneg (tsum_nonneg hg₀) _)) hC
    _ = _ := by
      have h : Real.exp ((κ+c) * Real.sqrt (s*u)) =
          Real.exp (κ * Real.sqrt (s*u)) * Real.exp (c * Real.sqrt (s*u)) := by
        rw [add_mul, Real.exp_add]
      rw [h]
      unfold C δ
      ring

/-- The fixed-primitive long UV estimate applies to the physical paired
shell test. The signed internal window remains arbitrary, including the
full window and any omitted finite complement. -/
theorem physicalT3_pinnedUVPairWindow_long_mass_le_of_shellBounds
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (V : JetKernel (movingNativeChart O).shell.p) (cut : TorusFirstStepCutoff) (r : ℝ) (hr : r ≠ 0)
    (P : TorusFirstTreesPlanarInput) (v : Fin 4 → ↥(P.support : Set HexVertex))
    {κ c c₁ cΓ : ℝ} (hκ : 0 ≤ κ) (hc : 0 ≤ c) (hc₁ : 0 ≤ c₁)
    (hd : ∀ i, ‖physicalTorusUVJetFactor G S O 0 i - 1‖ ≤ 1/2)
    (hm : jetWickAdaptedRadius (physicalNativeShellChart (movingNativeChart O)) 0 < Real.pi)
    (hg : SourceRGShellBounds (physicalNativeShellChart (movingNativeChart O)) 0 κ c₁ cΓ
      (PhysicalT2BulkHistory.shells (movingNativeChart O) V 0))
    (W : (Fin 3 → Pt) → Fin 2 → Fin 2 →
      Finset ((Pt ⧸ torusFirstStepModePeriodLattice T) × (Pt ⧸ torusFirstStepModePeriodLattice T)))
    (test : Pt → ℂ) (B sign : ℂ) {K : ℝ} (hK : 0 ≤ K) (htest : ∀ x, ‖test x‖ ≤ K) :
    let s := infraredScale (physicalNativeShellChart (movingNativeChart O)).shell 0
    let p (i : Fin 4) := torusFirstStepModeCoordinates (v i).val.1
    let f := firstIntegrationExternalKernel cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.val) 0
    let g (z : Pt) := firstIntegrationSpatialWeight ((κ+c) * Real.sqrt s) z * ‖f z‖
    Summable g →
    let colour : Fin 4 → Fin 2 := ![1,0,1,0]
    let z (x : Fin 3 → Pt) : Fin 4 → Pt := ![0,x 0,x 1,x 2]
    let d (x : Fin 3 → Pt) : Fin 4 → Pt := ![p 0,x 0-p 1,p 2-x 1,x 2-p 3]
    let L (x : Fin 3 → Pt) :=
      vacuumInputConnectingLength P + ∑ i, firstIntegrationLatticeLength (d x i)
    let I := {x : Fin 3 → Pt // vacuumTreeSystole T / 4 ≤ L x}
    let row (x : I) := (sign * (Nat.factorial 4 : ℂ) * B *
      physicalT3PinnedUVInternalPair G S O V (x.val 1) (x.val 2) (W x.val) * test (x.val 0)) *
      ∏ i, physicalT3OuterSiteLine (T := T) cut G.twist r (colour i)
        (torusFirstStepModeCoordinates.symm (p i)) (torusFirstStepModeCoordinates.symm (z x.val i)) 0
    let mass (x : I) := jetPositionWeight κ s ![0,x.val 0] * ‖row x‖
    Summable mass ∧ (∑' x, mass x) ≤
      Real.exp (-c * Real.sqrt (s * (vacuumTreeSystole T / 4))) *
        (‖sign‖ * (Nat.factorial 4 : ℝ) * ‖B‖ * (16 * (c₁ / s)) * K *
          Real.exp ((κ+c) * Real.sqrt (s * vacuumInputConnectingLength P)) *
          g (p 0) * (∑' z, g z)^3) := by
  intro s p f g hsum colour z d L I row mass
  let A (x : Fin 3 → Pt) := sign * (Nat.factorial 4 : ℂ) * B *
    physicalT3PinnedUVInternalPair G S O V (x 1) (x 2) (W x) * test (x 0)
  let M := ‖sign‖ * (Nat.factorial 4 : ℝ) * ‖B‖ * (16 * (c₁ / s)) * K
  have hs : 0 ≤ s := div_nonneg
    (physicalNativeShellChart (movingNativeChart O)).shell.dStar.property.le (by positivity)
  have hM : 0 ≤ M := by
    dsimp only [M]
    positivity
  have hA (x : Fin 3 → Pt) : ‖A x‖ ≤ M := by
    have hp := physicalT3_pinnedUVInternalPair_norm_le_of_shellBounds G S O V
      (x 1) (x 2) (W x) hκ hc₁ hd hm hg
    simp only [A, M, norm_mul, Complex.norm_natCast]
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left hp (by positivity))
      (htest _) (norm_nonneg _)
      (mul_nonneg (by positivity) (mul_nonneg (by norm_num) (div_nonneg hc₁ hs)))
  exact physicalT3_uvPinnedPrimitive_long_mass_le_of_factorBound T cut G.twist r hr
    κ s c hκ hs hc P v A hM hA hsum

end TiltedIsing.Impl.RG.Packet3
