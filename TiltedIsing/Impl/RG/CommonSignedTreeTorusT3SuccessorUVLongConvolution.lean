-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPinnedLongMass
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitPath
import Mathlib.Tactic

/-! # The long pinned convolution of the four plane UV lines -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Weak51
open scoped ENNReal

/-- Bound the position-window convolution with its own kernel. The root
factor stays at the pinned primitive slot, while precisely three outgoing
displacements are freely summed. The signed ordered upper test is included
in the amplitude at every retained tuple. -/
theorem physicalT3_uvPinnedKernel_long_mass_le_of_factorBound
    (R : ℝ) (f : Pt → ℂ)
    (κ s c : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s) (hc : 0 ≤ c)
    (P : TorusFirstTreesPlanarInput) (v : Fin 4 → ↥(P.support : Set HexVertex))
    (A : (Fin 3 → Pt) → ℂ) {M : ℝ} (hM : 0 ≤ M) (hA : ∀ x, ‖A x‖ ≤ M) :
    let p (i : Fin 4) := torusFirstStepModeCoordinates (v i).val.1
    let g (z : Pt) := firstIntegrationSpatialWeight ((κ+c) * Real.sqrt s) z * ‖f z‖
    Summable g →
    let d (x : Fin 3 → Pt) : Fin 4 → Pt := ![p 0,x 0-p 1,p 2-x 1,x 2-p 3]
    let L (x : Fin 3 → Pt) :=
      vacuumInputConnectingLength P + ∑ i, firstIntegrationLatticeLength (d x i)
    let I := {x : Fin 3 → Pt // R ≤ L x}
    let row (x : I) := A x.val * ∏ i, f (d x.val i)
    let mass (x : I) := jetPositionWeight κ s ![0,x.val 0] * ‖row x‖
    Summable mass ∧ (∑' x, mass x) ≤
      Real.exp (-c * Real.sqrt (s * R)) *
        (M * Real.exp ((κ+c) * Real.sqrt (s * vacuumInputConnectingLength P)) *
          g (p 0) * (∑' z, g z)^3) := by
  intro p g hg d L I row mass
  let a := κ * Real.sqrt s
  let u := vacuumInputConnectingLength P
  let δ := Real.exp (-c * Real.sqrt (s*R))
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
  have hreserve (x : I) :
      1 ≤ (δ * Real.exp (c * Real.sqrt (s*u))) *
        ∏ i, firstIntegrationSpatialWeight (c * Real.sqrt s) (d x.val i) := by
    let t : Option (Fin 4) → ℝ := fun i => i.elim u (fun j => firstIntegrationLatticeLength (d x.val j))
    have ht (i : Option (Fin 4)) : 0 ≤ t i := by
      cases i with
      | none => exact vacuumInputConnectingLength_nonneg P
      | some i => exact momentumNorm_nonneg _
    have hlen : R ≤ ∑ i, t i := by
      rw [Fintype.sum_option]
      exact x.property
    have h := finiteVolumeWinding_sqrt_length_le Finset.univ s t (fun _ => s) hs
      (fun i _ => ht i) (fun _ _ => le_rfl) R hlen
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
    change c * Real.sqrt (s*R) ≤ c * (Real.sqrt (s*u) +
      ∑ i, Real.sqrt (s * firstIntegrationLatticeLength (d x.val i))) at h'
    linarith only [h']
  let C := δ * Real.exp (c * Real.sqrt (s*u)) * M
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) hM
  have hdom (x : I) : mass x ≤ C * major x.val := by
    change jetPositionWeight κ s ![0,x.val 0] * ‖row x‖ ≤ _
    simp only [row, norm_mul, norm_prod]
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

/-- Sum the long convolution over its original history index. A
constant upper test cost and the quadratic field normalization are
outside the pinned profile sum. This applies to any retained subfamily
of the long tuples, including an omitted window. -/
theorem physicalT3_uvPinnedKernel_longHistoryMass_le_of_rootProfile
    {H : Type*} (R : ℝ) (f : Pt → ℂ)
    (κ s c ρ : ℝ) (hκ : 0 ≤ κ) (hs : 0 < s) (hc : 0 ≤ c)
    (P : H → TorusFirstTreesPlanarInput) (v : ∀ h, Fin 4 → ↥((P h).support : Set HexVertex))
    (A : H → (Fin 3 → Pt) → ℂ) (M : H → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hM : ∀ h, 0 ≤ M h) (hA : ∀ h x, ‖A h x‖ ≤ K * M h) (B : ℝ≥0∞) :
    let p (h : H) (i : Fin 4) := torusFirstStepModeCoordinates (v h i).val.1
    let g (z : Pt) := firstIntegrationSpatialWeight ((κ+c) * Real.sqrt s) z * ‖f z‖
    Summable g →
    (∑' h, ENNReal.ofReal (Real.exp ((κ+c) * Real.sqrt (s * vacuumInputConnectingLength (P h)))) *
      ENNReal.ofReal (M h) * ENNReal.ofReal (g (p h 0))) ≤ B →
    let d (h : H) (x : Fin 3 → Pt) : Fin 4 → Pt := ![p h 0,x 0-p h 1,p h 2-x 1,x 2-p h 3]
    let I (h : H) := {x : Fin 3 → Pt // R ≤ vacuumInputConnectingLength (P h) +
      ∑ i, firstIntegrationLatticeLength (d h x i)}
    ∀ (keep : (Σ h, I h) → Prop) [DecidablePred keep],
      (∑' a : Σ h, I h, if keep a then
        ENNReal.ofReal (ρ^2 / (2*s) * (jetPositionWeight κ s ![0,a.2.val 0] *
          ‖A a.1 a.2.val * ∏ i, f (d a.1 a.2.val i)‖)) else 0) ≤
      ENNReal.ofReal (Real.exp (-c * Real.sqrt (s * R)) * (ρ^2 / (2*s)) * K * (∑' z, g z)^3) * B := by
  intro p g hg hB d I keep _
  let E := Real.exp (-c * Real.sqrt (s * R))
  let r := ρ^2 / (2*s)
  let L := (∑' z, g z)^3
  let u h := Real.exp ((κ+c) * Real.sqrt (s * vacuumInputConnectingLength (P h)))
  have hr : 0 ≤ r := by dsimp only [r]; positivity
  have hg' (z : Pt) : 0 ≤ g z := mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  have hL : 0 ≤ L := pow_nonneg (tsum_nonneg hg') _
  rw [ENNReal.tsum_sigma']
  refine le_trans (b := ∑' h, ENNReal.ofReal (E * r * K * L) *
    (ENNReal.ofReal (u h) * ENNReal.ofReal (M h) * ENNReal.ofReal (g (p h 0)))) ?_ ?_
  · apply ENNReal.tsum_le_tsum
    intro h
    let F (x : I h) := jetPositionWeight κ s ![0,x.val 0] *
      ‖A h x.val * ∏ i, f (d h x.val i)‖
    have hF (x : I h) : 0 ≤ F x := mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
    obtain ⟨hS, hbound⟩ := physicalT3_uvPinnedKernel_long_mass_le_of_factorBound R f κ s c
      hκ hs.le hc (P h) (v h) (A h) (mul_nonneg hK (hM h)) (hA h) hg
    change Summable F at hS
    change (∑' x, F x) ≤ E * (K * M h * u h * g (p h 0) * L) at hbound
    calc
      _ ≤ ∑' x : I h, ENNReal.ofReal (r * F x) := by
        apply ENNReal.tsum_le_tsum
        intro x
        split_ifs
        · exact le_rfl
        · exact zero_le
      _ = ENNReal.ofReal (r * ∑' x, F x) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun x => mul_nonneg hr (hF x)) (hS.mul_left r),
          tsum_mul_left]
      _ ≤ ENNReal.ofReal (r * (E * (K * M h * u h * g (p h 0) * L))) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hbound hr)
      _ = _ := by
        rw [show r * (E * (K * M h * u h * g (p h 0) * L)) =
          (E * r * K * L) * ((u h * M h) * g (p h 0)) by ring]
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ E * r * K * L),
          ENNReal.ofReal_mul (mul_nonneg (Real.exp_nonneg _) (hM h)),
          ENNReal.ofReal_mul (Real.exp_nonneg _)]
  · rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hB bot_le

end TiltedIsing.Impl.RG.Packet3
