-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVLongReceiving
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3CommonUpperWindow
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneUpperOrder
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVQuarticOrderCoordinate

/-! # The common ordered site test of a native UV image tuple -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Grassmann Lozenge Transfer Weak51

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => Pt ⧸ Γ[T]
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- The four physical site evaluations as a single linear test on
the emitted modes. The test keeps the order of its internal and
surviving sites, including any repetitions. -/
@[expose] noncomputable def uvQuarticSiteReadoutMap
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (u : Fin 4 → JetLeg × Q[T]) :
    GeneratorSpace G.modes →ₗ[ℂ] GeneratorSpace 2 where
  toFun v i := physicalT3AssignedSiteReadout G v (u i).1.1 (u i).2
  map_add' v w := by
    funext i
    unfold physicalT3AssignedSiteReadout
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp [add_mul]
  map_smul' a v := by
    funext i
    unfold physicalT3AssignedSiteReadout
    change _ = a * _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp [mul_assoc]

/-- At a fixed original native UV history and image tuple, complete
the incoming upper orders before collecting the tested exterior
coordinate. The independent mask can keep any placements of that
tuple. Its signed omission uses the same site lines, BBF multiplier
and ordered receiving test. The original raw degree factorial has
cancelled the upper quartic divisor. -/
theorem uvNativeImage_upperOrderWindow_eq_testedCoordinate_sub_omitted
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (o : X[T] → HexCoord) {images : Fin (2*d) → Finset Γ[T]}
    (p : Fin 4 → Fin (Fintype.card X[T]) × Fin 2) (b : Fin 4 → UVOutgoingImageAddress images)
    (hc : ∀ i, (out (b i).1).2 = decide ((p i).2 = 0))
    (u : Fin 4 → JetLeg × Q[T]) (W : Finset (Equiv.Perm (Fin 4))) (B : ℂ) :
    let v (i : Fin 4) : GeneratorSpace G.modes :=
      fun k => uvRetainedImageEntry G S O cut r out 0 o (p i) k (b i)
    let lines := ∏ i, physicalT3OuterSiteLine cut G.twist r (p i).2
      (o (rgBerezinCoordinateIndex T (p i).1)) (o (out (b i).1).1) (b i).2.val
    let row (σ : Equiv.Perm (Fin 4)) :=
      (B * (σ.sign : ℂ) * lines) *
        (∏ i, physicalT3UVReceivingCoefficient G S O 0 (p i).2 (out (b i).1).1
          (u (σ i)).1.1 (u (σ i)).2) / (Nat.factorial 2 : ℂ)
    (∑ σ ∈ W, row σ) =
      B * (monomialBasis 2).coord Finset.univ
        (ExteriorAlgebra.map (uvQuarticSiteReadoutMap G u) (ExteriorAlgebra.ιMulti ℂ 4 v)) /
        (Nat.factorial 2 : ℂ) - ∑ σ ∈ Finset.univ \ W, row σ := by
  intro v lines row
  let I : Finset (Fin (2 * 2)) := Finset.univ
  have hI : I.card = 4 := by simp [I]
  have hI' (i : Fin 4) : I.orderEmbOfFin hI i = i := by
    have h : (fun i : Fin 4 => i) = I.orderEmbOfFin hI :=
      Finset.orderEmbOfFin_unique hI (fun _ => Finset.mem_univ _) (fun _ _ h => h)
    exact (congrFun h i).symm
  let w (i : Fin 4) := uvQuarticSiteReadoutMap G u (v i)
  have hw (i j : Fin 4) : w i j =
      physicalT3OuterSiteLine cut G.twist r (p i).2
        (o (rgBerezinCoordinateIndex T (p i).1)) (o (out (b i).1).1) (b i).2.val *
      physicalT3UVReceivingCoefficient G S O 0 (p i).2 (out (b i).1).1 (u j).1.1 (u j).2 := by
    change physicalT3AssignedSiteReadout G (v i) (u j).1.1 (u j).2 = _
    rw [show v i = fun k => uvRetainedImageEntry G S O cut r out 0 o (p i) k (b i) from rfl,
      uvRetainedImageEntry_siteReadout_eq_receivingCoefficient, ite_eq_left (hc i)]
  have hrow (σ : Equiv.Perm (Fin 4)) :
      row σ = B * ((σ.sign : ℂ) * ∏ i, w i (I.orderEmbOfFin hI (σ i))) /
        (Nat.factorial 2 : ℂ) := by
    simp only [row, hI', hw, Finset.prod_mul_distrib, lines, mul_assoc]
  have hfull : (∑ σ, row σ) =
      B * (monomialBasis 2).coord I
        (ExteriorAlgebra.map (uvQuarticSiteReadoutMap G u) (ExteriorAlgebra.ιMulti ℂ 4 v)) /
        (Nat.factorial 2 : ℂ) := by
    simp only [hrow, ← Finset.sum_div, ← Finset.mul_sum, uvQuarticOrderSum_eq_coordinate I hI w,
      ExteriorAlgebra.map_apply_ιMulti]
    rfl
  rw [← hfull, ← Finset.sum_sdiff (Finset.subset_univ W) (f := row), add_sub_cancel_left]

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
