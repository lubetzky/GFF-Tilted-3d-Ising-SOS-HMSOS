-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldFibreBalance
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVPinnedFieldReadout

/-! # Reading a native image fibre at first exterior site zero -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical FirstSourceGaussianBanach

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- Include an ordered native site coefficient in the zero-jet column of
the receiving chart. -/
@[expose] noncomputable def physicalT3UVFieldZeroJetFibre
    {Q : Type*} (c : (n : ℕ) → (Fin (n+2) → Fin 4) → (Fin (n+2) → Q) → ℂ)
    (n : ℕ) (a : Fin (n+2) → JetLeg) (x : Fin (n+2) → Q) : ℂ :=
  if (fun i => (a i).2) = (fun _ => JetMultiIndex.zero) then c n (fun i => (a i).1) x else 0

private theorem uvFieldZeroJetFibre_readout
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T) (D : AdaptedInfraredCutoffData)
    (c : (n : ℕ) → (Fin (n+2) → Fin 4) → (Fin (n+2) → Q[T]) → ℂ)
    (n : ℕ) :
    (∑ a : Fin (n+2) → JetLeg, ∑ x : Fin (n+2) → Q[T],
      physicalT3UVFieldZeroJetFibre c n a x • ExteriorAlgebra.ιMulti ℂ (n+2) (fun i =>
        physicalT3SiteGenerator G D (a i, x i))) =
      ∑ α : Fin (n+2) → Fin 4, ∑ x : Fin (n+2) → Q[T], c n α x •
        ExteriorAlgebra.ιMulti ℂ (n+2) (fun i =>
          physicalT3SiteGenerator G D ((α i, JetMultiIndex.zero), x i)) := by
  let e := Equiv.arrowProdEquivProdArrow (Fin (n+2)) (fun _ => Fin 4) (fun _ => JetMultiIndex)
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro α _
  let z : Fin (n+2) → JetMultiIndex := fun _ => JetMultiIndex.zero
  rw [Finset.sum_eq_single z]
  · simp only [physicalT3UVFieldZeroJetFibre, e, Equiv.arrowProdEquivProdArrow_symm_apply,
      ite_true, z]
  · intro m _ hm
    dsimp only [z] at hm
    simp only [physicalT3UVFieldZeroJetFibre, e, Equiv.arrowProdEquivProdArrow_symm_apply,
      ite_eq_right hm, zero_smul, Finset.sum_const_zero]
  · simp

/-- The pinned receiving readout follows from translation of the signed
native coefficients at absolute receiving words, before projection.
The origin is zero in the row used by the chart. -/
theorem physicalT3_uvNativeFieldOrder_eq_pinnedImageFibres_of_translation
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (k : ℕ)
    (o : X[T] → HexCoord) (ho : ∀ q, (o q : X[T]) = q) :
    let X : CoefficientRgFiniteSource (∅ : Finset CoefficientRgEdge) := 0
    let D := physicalNativeShellChart (movingNativeChart O)
    let proj := ExteriorAlgebra.map (G.projection D 0)
    let c (n : ℕ) := physicalT3UVFieldImageFibre F β ξ hT G S O cut r k o (n+2)
    let pin (i : FiniteVolumeJetIndex Γ[T]) :=
      physicalT3UVFieldZeroJetFibre c i.1 i.2.1 (Fin.cons 0 i.2.2)
    (∀ n α x (t : Q[T]), c n α (fun j => x j + t) = c n α x) →
    proj (physicalT3NativeUVReceivingRowPolynomial G D (physicalT3UVPinSiteCoefficient G D pin)) =
      proj (physicalTorusUVSiteFieldLogOrder F β ξ hT G S O cut r G.sites X 0 (k+1) -
        physicalTorusUVSiteLogOrder F β ξ hT G S O cut r G.sites X 0 (k+1) • 1) := by
  intro X D proj c pin hTranslate
  let C := physicalT3UVFieldZeroJetFibre c
  have hB (n : ℕ) (a : Fin (n+2) → JetLeg) (ha : ¬ InfraredBalancedLabels (fun i => (a i).1))
      (x : Fin (n+2) → Q[T]) : C n a x = 0 := by
    have hz : c n (fun i => (a i).1) x = 0 :=
      physicalT3_uvFieldImageFibre_eq_zero_of_unbalanced F β ξ hT G S O cut r k o _ _ x ha
    simp only [C, physicalT3UVFieldZeroJetFibre, hz, ite_self]
  have hShift (n : ℕ) (a : Fin (n+2) → JetLeg) (x : Fin (n+2) → Q[T]) (t : Q[T]) :
      C n a (fun j => x j + t) = C n a x := by
    simp only [C, physicalT3UVFieldZeroJetFibre, hTranslate]
  apply congrArg proj
  rw [physicalT3_uvReceivingRowPolynomial_eq_absoluteSites_of_translation G D C hB hShift,
    physicalT3_uvNativeFieldOrder_eq_signedImageFibres F β ξ hT G S O cut r k o ho]
  exact Finset.sum_congr rfl fun n _ => uvFieldZeroJetFibre_readout G D c n

end TiltedIsing.Impl.RG.Packet3
