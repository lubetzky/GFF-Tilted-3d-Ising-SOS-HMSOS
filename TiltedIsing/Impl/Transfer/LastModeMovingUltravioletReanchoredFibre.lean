-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletOrderedTranslation
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRelativeLifts
public import TiltedIsing.Impl.RG.TorusFirstStepImageIdentification
import TiltedIsing.Impl.RG.TorusFirstStepImagePlanarLift

/-! # The moving planar fibre at a varying output root -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann
open scoped Classical

private theorem translatePattern_translatePattern (a b : HexCoord) (P : RGPlanarPattern) :
    firstBulkTranslatePattern b (firstBulkTranslatePattern a P) =
      firstBulkTranslatePattern (a + b) P := by
  apply Subtype.ext
  apply Subtype.ext
  rw [firstBulkTranslatePattern_set, firstBulkTranslatePattern_set, firstBulkTranslatePattern_set,
    Set.image_image]
  apply congrArg (fun f => f '' P.val.val)
  funext e
  rcases e with ⟨⟨x, c⟩, ⟨y, d⟩⟩
  simp only [rgTranslatePlanarEdge, translateHex, add_assoc]

variable {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
variable {A : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ A.betaRange}
variable {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}

/-- The principal planar fibre sum can be recentered at the first quotient
site's representative. Every input period lift is then based at the translated
pattern and the free exterior periods are measured relative to zero. The
fixed character factor is determined by the representatives alone
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingPlanarOrderedFibre_reanchor
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C) (member : ι)
    (c : ℝ) (sites : ℕ ≃ HexCoord) (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput)
    (Γ : AddSubgroup HexCoord) {e : ℕ} (root : HexCoord ⧸ Γ) (tail : Fin e → HexCoord ⧸ Γ)
    (colour : Fin (e + 1) → Bool) (χ : Fin e → AddChar Γ ℂ) :
    let I := (Fin (i.1 + 1) → Γ)
    let J := {δ : Fin (e + 1) → Γ // δ 0 = 0}
    let x j := infraredTorusImageEquiv Γ (Fin.cons (α := fun _ => HexCoord ⧸ Γ) root tail j, 0)
    let v (δ : J) j := torusFirstStepImageOutputOccurrence (x j + (δ.val j).val, colour j)
    let E := lastModeUltravioletRelativeOutputLifts Γ root tail
    let v₀ (ζ : Fin e → Γ) j := torusFirstStepImageOutputOccurrence
      (Fin.cons (α := fun _ => HexCoord) 0
        (finiteVolumeRelativeImageEquiv Γ (Fin e) (fun j => tail j - root, ζ)) j, colour j)
    let δ₀ : J := ⟨0, rfl⟩
    let lift (a : HexCoord) (Z : I) : FirstTreeInputTupleIndex FirstTreeCanonicalInput :=
      ⟨i.1, fun j => (firstBulkTranslatePattern ((Z j).val + a) (i.2 j).1, (i.2 j).2)⟩
    let coeff (p : FirstTreeInputTupleIndex FirstTreeCanonicalInput) (u : Fin (e + 1) → FieldOccurrence) :=
      initialEndpoint_orderingSign u * movingFirstStepSignedGlobalCoefficient Q L M D member c sites p
        (Finset.univ.image u)
    (∏ j, χ j (E δ₀ j)) *
      (∑' z : I × J, (∏ j : Fin e, χ j (z.2.val j.succ)) * coeff (lift 0 z.1) (v z.2)) =
      (∑' z : I × (Fin e → Γ),
        (∏ j, χ j (z.2 j)) * coeff (lift (-x 0) z.1) (v₀ z.2)) := by
  intro I J x v E v₀ δ₀ lift coeff
  rw [← ((Equiv.refl I).prodCongr E).tsum_eq, ← tsum_mul_left]
  apply tsum_congr
  intro z
  rcases z with ⟨Z, δ⟩
  change _ = (∏ j, χ j (E δ j)) * coeff (lift (-x 0) Z) (v₀ (E δ))
  have hperiod (j : Fin e) : E δ j = E δ₀ j + δ.val j.succ := by
    dsimp only [E, lastModeUltravioletRelativeOutputLifts, Equiv.coe_fn_mk, δ₀]
    rw [Pi.zero_apply, add_zero]
  have hχ : (∏ j, χ j (E δ j)) = (∏ j, χ j (E δ₀ j)) * ∏ j, χ j (δ.val j.succ) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun j _ => by rw [hperiod j, AddChar.map_add_eq_mul])
  have hphysical : FirstTreePhysicalSupport (Finset.univ.image (v δ)) := by
    intro a ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
    cases h : colour j <;> simp [v, torusFirstStepImageOutputOccurrence, firstTreePlanarOccurrence, h]
  have hword : v₀ (E δ) = firstBulkFieldTranslation (-x 0) ∘ v δ := by
    funext j
    have hx := congrFun (lastMode_ultraviolet_pinnedOutputLift_eq_relativeImage Γ root tail δ) j
    change x j + (δ.val j).val - x 0 = _ at hx
    change torusFirstStepImageOutputOccurrence
      (Fin.cons (α := fun _ => HexCoord) 0
        (finiteVolumeRelativeImageEquiv Γ (Fin e) (fun j => tail j - root, E δ)) j, colour j) = _
    rw [← hx, sub_eq_add_neg]
    apply Prod.ext
    · rfl
    · exact selectedPatchFourierCoord_neg_add (x j + (δ.val j).val) (-x 0)
  have hlift : firstBulkTupleTranslation (-x 0) (lift 0 Z) = lift (-x 0) Z := by
    have ht : ∀ j, firstBulkInputTranslation (-x 0) ((lift 0 Z).2 j) = (lift (-x 0) Z).2 j := by
      intro j
      change (firstBulkTranslatePattern (-x 0)
          (firstBulkTranslatePattern ((Z j).val + 0) (i.2 j).1), (i.2 j).2) =
        (firstBulkTranslatePattern ((Z j).val + -x 0) (i.2 j).1, (i.2 j).2)
      rw [add_zero, translatePattern_translatePattern]
    exact congrArg (Sigma.mk i.1) (funext ht)
  have hcoeff := lastMode_movingPlanarOrderedCoefficient_translate Q L M D member c sites (-x 0)
    (lift 0 Z) (v δ) hphysical
  change coeff (firstBulkTupleTranslation (-x 0) (lift 0 Z)) (firstBulkFieldTranslation (-x 0) ∘ v δ) =
    coeff (lift 0 Z) (v δ) at hcoeff
  rw [hχ, hword, ← hlift, hcoeff, mul_assoc]

end TiltedIsing.Impl.Transfer
