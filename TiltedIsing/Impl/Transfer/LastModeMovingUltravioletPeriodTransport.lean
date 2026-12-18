-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletChartConvention
public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesFermiSupport
import TiltedIsing.Impl.RG.TorusFirstStepImageSelectedLines
import TiltedIsing.Impl.RG.TorusFirstStepSpatialCoordinates
import Mathlib.Tactic

/-! # Ordered image sums in the moving shell coordinates -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge
open scoped Classical

private theorem ultravioletFermiPhase_eq_prod {k : ℕ}
    (p : Fin 2 → ℝ × ℝ) (b : Fin k → Bool) (w : Fin k → Fin 2)
    (x : Fin k → HexCoord) :
    infraredFermiPhase p (fun j => (ultravioletWordLabels id b w j).1) x =
      ∏ j, finiteVolumeJetChargeCharacter (if b j then jetBlackLabel (w j)
        else jetWhiteLabel (w j)) (p (w j)) (x j) := by
  unfold infraredFermiPhase
  simp only [Finset.mul_sum, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro j _
  have hleg (c : Bool) (v : Fin 2) (z : HexCoord) :
      let a := if c then jetBlackLabel v else jetWhiteLabel v
      Complex.exp (Complex.I * (sourceMomentumDot
        (infraredSignedMomentum a (p (infraredLabelFlavor a))) (rgIntegerDisplacement z) : ℂ)) =
        finiteVolumeJetChargeCharacter a (p v) z := by
    cases c <;> fin_cases v <;>
      norm_num [infraredLabelFlavor, infraredSignedMomentum, jetLabelSign, jetBlackLabel,
        jetWhiteLabel, finiteVolumeJetChargeCharacter, sourceMomentumDot, momentumPairing,
        add_comm]
  exact hleg (b j) (w j) (x j)

set_option backward.isDefEq.respectTransparency false in
/-- The shell image sum of the Fermi-split ultraviolet kernel, with the
labels of the flipped physical word, has the inverse boundary characters
of the physical bulk row. The product in front records the change between
the two chosen lift representatives and the Fermi phases at them
(§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_ultravioletPeriodizedRow_eq_inversePhysicalImage
    [LinearOrder FieldOccurrence] (T : RGTorusShape) (y : Fin 3 → ℂ)
    (K : Finset FieldOccurrence → ℂ) (p : Fin 2 → ℝ × ℝ) (n : ℕ)
    (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n) (w : Fin (n + 2) → Fin 2) :
    let Γ := rgPeriodLattice T.basis
    let Λ := torusFirstStepModePeriodLattice T
    let R := torusFirstStepModeCoordinates
    let b j := !q.1 j
    let α j := (ultravioletWordLabels id b w j).1
    let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y)⁻¹
    let χ j := if b j.succ then (τ (w j.succ))⁻¹ else τ (w j.succ)
    let x j := -torusFirstStepModeQuotientEquiv T (q.2 j)
    let u j := -R (infraredTorusImageEquiv Γ (q.2 j, 0))
    let v j := infraredTorusImageEquiv Λ (x j, 0)
    finiteVolumeRelativePeriodization Λ (fun j => (χ j).compAddMonoidHom Λ.subtype)
        (fun z => initialEndpoint_fermiKernel K p (n + 2) α (Fin.cons 0 z)) x =
      ((∏ j, χ j (u j - v j)) * infraredFermiPhase p α (Fin.cons 0 u)) *
        torusFirstStepImageBulkRow Γ K n
          (fun _ j => (torusFirstStepImageTwist T y n q.1 j)⁻¹)
          (torusFirstStepImageColourFlip q) := by
  intro Γ Λ R b α τ χ x u v
  have hu (j : Fin (n + 1)) : (u j : HexCoord ⧸ Λ) = x j := by
    change QuotientAddGroup.mk' Λ (-R _) = _
    rw [map_neg]
    change -(↑(torusFirstStepModeCoordinates (infraredTorusImageEquiv Γ (q.2 j, 0))) :
      HexCoord ⧸ torusFirstStepModePeriodLattice T) = _
    rw [← torusFirstStepModeQuotientEquiv_mk, infraredTorusImageEquiv_quotient]
  let δ (j : Fin (n + 1)) : Λ := ⟨u j - v j, by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change QuotientAddGroup.mk' Λ (u j - v j) = 0
    rw [map_sub]
    change (u j : HexCoord ⧸ Λ) - (v j : HexCoord ⧸ Λ) = 0
    rw [hu, show (v j : HexCoord ⧸ Λ) = x j from infraredTorusImageEquiv_quotient Λ (x j) 0,
      sub_self]⟩
  let E := torusFirstStep_periodModeEquiv T
  let e : (Fin (n + 1) → Γ) ≃ (Fin (n + 1) → Λ) :=
    Equiv.piCongrRight fun j =>
      (Equiv.neg Γ).trans (E.toEquiv.trans (Equiv.addRight (δ j)))
  have he (γ : Fin (n + 1) → Γ) (j : Fin (n + 1)) :
      ((e γ j : Λ) : HexCoord) = -R ((γ j).val) + (u j - v j) := by
    change R (-((γ j).val)) + (u j - v j) = _
    rw [map_neg]
  let z (γ : Fin (n + 1) → Γ) (j : Fin (n + 1)) :=
    infraredTorusImageEquiv Γ (q.2 j, γ j)
  have hz (γ : Fin (n + 1) → Γ) :
      finiteVolumeRelativeImageEquiv Λ (Fin (n + 1)) (x, e γ) = fun j => -R (z γ j) := by
    funext j
    change infraredTorusImageEquiv Λ (x j, e γ j) = _
    rw [infraredTorusImageEquiv_add, he]
    change v j + (-R (γ j).val + (u j - v j)) = _
    rw [show z γ j = _ from infraredTorusImageEquiv_add Γ (q.2 j) (γ j), map_add]
    change _ = -(R _ + R _)
    rw [neg_add]
    change _ = u j + _
    abel
  have hcons (z : Fin (n + 1) → HexCoord) :
      (Fin.cons 0 (fun j => -R (z j)) : Fin (n + 2) → HexCoord) =
        fun j => -R ((Fin.cons (α := fun _ => HexCoord) 0 z) j) := by
    funext j
    refine Fin.cases ?_ (fun _ => rfl) j
    simp
  let φ j := finiteVolumeJetChargeCharacter
    (if b j then jetBlackLabel (w j) else jetWhiteLabel (w j)) (p (w j))
  have hphase (j : Fin (n + 1)) (γ : Γ) :
      χ j (-R γ.val) * φ j.succ (-R γ.val) =
        (torusFirstStepImageTwist T y n q.1 j γ)⁻¹ := by
    change _ = (torusFirstStepImageBoundaryCharacter T y (q.1 j.succ) γ)⁻¹
    rw [← show torusFirstStepImageBoundaryCharacter T y (b j.succ) γ =
      χ j (-R γ.val) * φ j.succ (-R γ.val) from
        by
          cases hb : b j.succ <;>
            simpa only [χ, φ, R, τ, hb, Bool.false_eq_true, ite_false, ite_true,
              AddChar.inv_apply'] using
              (lastMode_ultravioletPeriodPhase_eq_bulkImage T y p (w j.succ) (b j.succ) γ).symm]
    cases h : q.1 j.succ <;>
      simp [b, h, torusFirstStepImageBoundaryCharacter, AddChar.map_neg_eq_inv]
  simp only [torusFirstStepImageBulkRow, finiteVolumeRelativePeriodization]
  rw [← e.tsum_eq, ← tsum_mul_left]
  apply tsum_congr
  intro γ
  simp only [AddChar.compAddMonoidHom_apply, AddSubgroup.subtype_apply, hz]
  rw [hcons, initialEndpoint_fermiKernel,
    lastMode_ultravioletChartOccurrence_eq_bulkImage_flip]
  have hocc :
      (fun j => torusFirstStepImageOutputOccurrence ((Fin.cons (α := fun _ => HexCoord) 0 (z γ)) j, !b j)) =
        fun j => firstTreePlanarOccurrence ((Fin.cons (α := fun _ => HexCoord) 0 (z γ)) j,
          (torusFirstStepImageColourFlip q).1 j) := by
    funext j
    simp [torusFirstStepImageOutputOccurrence, torusFirstStepImageColourFlip, b]
  rw [hocc]
  have hp (X : Fin (n + 2) → HexCoord) (hX : X 0 = 0) :
      infraredFermiPhase p α X = ∏ j : Fin (n + 1), φ j.succ (X j.succ) := by
    rw [ultravioletFermiPhase_eq_prod]
    change (∏ j, φ j (X j)) = _
    rw [Fin.prod_univ_succ, hX, AddChar.map_zero_eq_one, one_mul]
  let X : Fin (n + 2) → HexCoord := fun j => -R ((Fin.cons (α := fun _ => HexCoord) 0 (z γ)) j)
  change (∏ j, χ j (↑(e γ j) : HexCoord)) * (_ * infraredFermiPhase p α X) =
    ((∏ j, χ j (u j - v j)) * infraredFermiPhase p α (Fin.cons 0 u)) * _
  rw [hp X (by simp [X]), hp (Fin.cons 0 u) rfl]
  change (∏ j, χ j (↑(e γ j) : HexCoord)) * (_ * ∏ j, φ j.succ (-R (z γ j))) =
    ((∏ j, χ j (u j - v j)) * (∏ j, φ j.succ (u j))) *
      ((∏ j, ((torusFirstStepImageTwist T y n q.1 j)⁻¹) (γ j)) * _)
  have hφ (j : Fin (n + 1)) :
      φ j.succ (-R (z γ j)) = φ j.succ (u j) * φ j.succ (-R (γ j).val) := by
    rw [show z γ j = _ from infraredTorusImageEquiv_add Γ (q.2 j) (γ j), map_add, neg_add,
      AddChar.map_add_eq_mul]
  simp_rw [he, AddChar.map_add_eq_mul, hφ, Finset.prod_mul_distrib, AddChar.inv_apply']
  have hprod :
      (∏ j, χ j (-R (γ j).val)) * (∏ j, φ j.succ (-R (γ j).val)) =
        ∏ j, (torusFirstStepImageTwist T y n q.1 j (γ j))⁻¹ := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => hphase j (γ j)
  rw [← hprod, show finiteVolumeRelativeImageEquiv Γ (Fin (n + 1))
    ((torusFirstStepImageColourFlip q).2, γ) = z γ from rfl]
  ring

end TiltedIsing.Impl.Transfer
