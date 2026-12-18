-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldAlternatingTranslation
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldImagePin
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldImagePin
import all TiltedIsing.Impl.RG.CoefficientRgReferenceProjectedPolynomial

/-! # Native positive-order receiving polynomial with its first leg pinned -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical FirstSourceGaussianBanach

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- The signed positive-order native chart row. Original images and
histories are summed at ordered sites, with the signed receiving
permutation sum evaluated at first site zero. -/
@[expose] noncomputable def physicalT3UVPinnedAlternatingImageFibre
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (k : ℕ) (o : X[T] → HexCoord) :
    FiniteVolumeJetIndex Γ[T] → ℂ :=
  let D := physicalNativeShellChart (movingNativeChart O)
  let c (n : ℕ) (α : Fin (n+2) → Fin 4) (x : Fin (n+2) → Q[T]) :=
    physicalT3UVFieldAlternatingImageFibre
      (fun z => physicalT3UVFieldImageFibre F β ξ hT G S O cut r k o (n+2)
        (fun i => (z i).1) (fun i => (z i).2)) (fun i => (α i,x i))
  physicalT3UVPinSiteCoefficient G D (fun j =>
    physicalT3UVFieldZeroJetFibre c j.1 j.2.1 (Fin.cons 0 j.2.2))

/-- One positive native connected order reads its signed first-leg-pinned
receiving fibres on the actual shifted grid. The row uses the original
histories with the two charge conventions, inverse jet and residual
cofactor retained, in alternating receiving order. -/
theorem physicalT3_uvNativeFieldOrder_eq_pinnedAlternatingImageFibre
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (y : DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar)
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (hβ : β ∈ F.betaRange) (ξ : Ξ) (hξ : ξ ∈ F.parameterRange)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (hf : S.family = P.fast i)
    (hy : hf ▸ S.member = y) (r : ℝ) (hr : r ≠ 0) (k : ℕ)
    (o : X[T] → HexCoord) (ho : ∀ q, (o q : X[T]) = q) :
    let O := P.O i y
    let cut := P.cut i
    let D := physicalNativeShellChart (movingNativeChart O)
    let proj := ExteriorAlgebra.map (G.projection D 0)
    let X : CoefficientRgFiniteSource (∅ : Finset CoefficientRgEdge) := 0
    proj (physicalT3NativeUVReceivingRowPolynomial G D
      (physicalT3UVPinnedAlternatingImageFibre F β ξ hT G S O cut r k o)) =
      proj (physicalTorusUVSiteFieldLogOrder F β ξ hT G S O cut r G.sites X 0 (k+1) -
        physicalTorusUVSiteLogOrder F β ξ hT G S O cut r G.sites X 0 (k+1) • 1) := by
  intro O cut D proj X
  let raw (n : ℕ) (v : Fin (n+2) → Fin 4 × Q[T]) :=
    physicalT3UVFieldImageFibre F β ξ hT G S O cut r k o (n+2)
      (fun j => (v j).1) (fun j => (v j).2)
  let c (n : ℕ) (α : Fin (n+2) → Fin 4) (x : Fin (n+2) → Q[T]) :=
    physicalT3UVFieldAlternatingImageFibre (raw n) (fun j => (α j,x j))
  let C := physicalT3UVFieldZeroJetFibre c
  let pin (j : FiniteVolumeJetIndex Γ[T]) := C j.1 j.2.1 (Fin.cons 0 j.2.2)
  have hBal (n : ℕ) (α : Fin (n+2) → Fin 4) (x : Fin (n+2) → Q[T])
      (ha : ¬ InfraredBalancedLabels α) : c n α x = 0 := by
    dsimp only [c, physicalT3UVFieldAlternatingImageFibre]
    suffices (∑ σ : Equiv.Perm (Fin (n+2)), (Equiv.Perm.sign σ : ℂ) *
        raw n ((fun j => (α j,x j)) ∘ σ)) = 0 by rw [this, mul_zero]
    apply Finset.sum_eq_zero
    intro σ _
    have hNot : ¬ InfraredBalancedLabels (α ∘ σ) := fun h =>
      ha ((referenceBalancedLabels_comp_perm α σ).mp h)
    exact mul_eq_zero.mpr (Or.inr
      (physicalT3_uvFieldImageFibre_eq_zero_of_unbalanced F β ξ hT G S O cut r k o
        _ (α ∘ σ) (x ∘ σ) hNot))
  have hB (n : ℕ) (a : Fin (n+2) → JetLeg) (ha : ¬ InfraredBalancedLabels (fun j => (a j).1))
      (x : Fin (n+2) → Q[T]) : C n a x = 0 := by
    simp only [C, physicalT3UVFieldZeroJetFibre, hBal n _ x ha, ite_self]
  have hShift (n : ℕ) (a : Fin (n+2) → JetLeg) (x : Fin (n+2) → Q[T]) (t : Q[T]) :
      C n a (fun j => x j+t) = C n a x := by
    have h := physicalT3_uvAlternatingImageFibre_translate_on_member P i y F β hβ ξ hξ hT
      G S hf hy r hr k o ho n (fun j => ((a j).1,x j)) t
    have hc : c n (fun j => (a j).1) (fun j => x j+t) = c n (fun j => (a j).1) x := h
    simp only [C, physicalT3UVFieldZeroJetFibre, hc]
  apply congrArg proj
  change physicalT3NativeUVReceivingRowPolynomial G D (physicalT3UVPinSiteCoefficient G D pin) = _
  rw [physicalT3_uvReceivingRowPolynomial_eq_absoluteSites_of_translation G D C hB hShift,
    physicalT3_uvNativeFieldOrder_eq_alternatingImageFibres F β ξ hT G S O cut r k o ho]
  refine Finset.sum_congr rfl fun n _ => ?_
  refine (uvFieldZeroJetFibre_readout G D c n).trans ?_
  let read (z : Fin (n+2) → Fin 4 × Q[T]) :=
    physicalT3UVFieldAlternatingImageFibre (raw n) z •
      ExteriorAlgebra.ιMulti ℂ (n+2) (fun j =>
        physicalT3SiteGenerator G D (((z j).1, JetMultiIndex.zero), (z j).2))
  rw [← (Equiv.arrowProdEquivProdArrow (Fin (n+2)) (fun _ => Fin 4)
    (fun _ => Q[T])).symm.sum_comp read, Fintype.sum_prod_type]
  rfl

end TiltedIsing.Impl.RG.Packet3
