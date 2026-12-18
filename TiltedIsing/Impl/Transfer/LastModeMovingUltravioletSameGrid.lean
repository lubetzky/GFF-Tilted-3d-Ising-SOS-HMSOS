-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletChartConvention
public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesFermiSupport
public import TiltedIsing.Impl.RG.MovingFirstIntegrationPhysical
public import TiltedIsing.Impl.RG.JetKernelInitialEmbedding
import all TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPeriodTransport
import TiltedIsing.Impl.RG.TorusFirstStepImageSelectedLines
import TiltedIsing.Impl.RG.TorusFirstStepSpatialCoordinates
import Mathlib.Tactic

/-! # Ordered ultraviolet images on the carrier -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge
open scoped Classical

set_option backward.isDefEq.respectTransparency false in
/-- On the carrier the external word has the dual colours at the
physical positions (Rz), with the original twist. The stored coefficient
reads (-Rz), while the Fermi phase is evaluated at (Rz). The root
has zero displacement and the factor records the two lift sections
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_ultravioletPeriodizedRow_eq_sameGridImage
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
    let x j := torusFirstStepModeQuotientEquiv T (q.2 j)
    let u j := R (infraredTorusImageEquiv Γ (q.2 j, 0))
    let v j := infraredTorusImageEquiv Λ (x j, 0)
    finiteVolumeRelativePeriodization Λ (fun j => (χ j).compAddMonoidHom Λ.subtype)
        (fun z : Fin (n + 1) → HexCoord => initialEndpoint_orderedSupport K
          (initialEndpoint_originalTuple α (fun j => -(Fin.cons (α := fun _ => HexCoord) 0 z) j)) *
            infraredFermiPhase p α (Fin.cons 0 z)) x =
      ((∏ j, χ j (u j - v j)) * infraredFermiPhase p α (Fin.cons 0 u)) *
        torusFirstStepImagePhysicalBulkRow T y K n q := by
  intro Γ Λ R b α τ χ x u v
  have hu (j : Fin (n + 1)) : (u j : HexCoord ⧸ Λ) = x j := by
    change (↑(torusFirstStepModeCoordinates (infraredTorusImageEquiv Γ (q.2 j, 0))) :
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
      E.toEquiv.trans (Equiv.addRight (δ j))
  have he (γ : Fin (n + 1) → Γ) (j : Fin (n + 1)) :
      ((e γ j : Λ) : HexCoord) = R ((γ j).val) + (u j - v j) := rfl
  let z (γ : Fin (n + 1) → Γ) (j : Fin (n + 1)) :=
    infraredTorusImageEquiv Γ (q.2 j, γ j)
  have hz (γ : Fin (n + 1) → Γ) :
      finiteVolumeRelativeImageEquiv Λ (Fin (n + 1)) (x, e γ) = fun j => R (z γ j) := by
    funext j
    change infraredTorusImageEquiv Λ (x j, e γ j) = _
    rw [infraredTorusImageEquiv_add, he]
    change v j + (R (γ j).val + (u j - v j)) = _
    rw [show z γ j = _ from infraredTorusImageEquiv_add Γ (q.2 j) (γ j), map_add]
    change _ = u j + _
    abel
  have hcons (z : Fin (n + 1) → HexCoord) :
      (Fin.cons 0 (fun j => R (z j)) : Fin (n + 2) → HexCoord) =
        fun j => R ((Fin.cons (α := fun _ => HexCoord) 0 z) j) := by
    funext j
    refine Fin.cases ?_ (fun _ => rfl) j
    simp
  let φ j := finiteVolumeJetChargeCharacter
    (if b j then jetBlackLabel (w j) else jetWhiteLabel (w j)) (p (w j))
  have hphase (j : Fin (n + 1)) (γ : Γ) :
      χ j (R γ.val) * φ j.succ (R γ.val) = torusFirstStepImageTwist T y n q.1 j γ := by
    have hp : χ j (-R γ.val) * φ j.succ (-R γ.val) =
        torusFirstStepImageBoundaryCharacter T y (b j.succ) γ := by
      cases hb : b j.succ <;>
        simpa only [χ, φ, R, τ, hb, Bool.false_eq_true, ite_false, ite_true, AddChar.inv_apply']
          using lastMode_ultravioletPeriodPhase_eq_bulkImage T y p (w j.succ) (b j.succ) γ
    have hi := congrArg (fun z : ℂ => z⁻¹) hp
    simp only [mul_inv_rev, AddChar.map_neg_eq_inv, inv_inv] at hi
    change _ = torusFirstStepImageBoundaryCharacter T y (q.1 j.succ) γ
    cases hq : q.1 j.succ <;>
      simpa [b, hq, torusFirstStepImageBoundaryCharacter, AddChar.inv_apply',
        AddChar.map_neg_eq_inv, mul_comm] using hi
  simp only [torusFirstStepImagePhysicalBulkRow, finiteVolumeRelativePeriodization]
  rw [← e.tsum_eq, ← tsum_mul_left]
  apply tsum_congr
  intro γ
  simp only [AddChar.compAddMonoidHom_apply, AddSubgroup.subtype_apply, hz]
  rw [hcons, lastMode_ultravioletChartOccurrence_eq_bulkImage_flip]
  have hp (X : Fin (n + 2) → HexCoord) (hX : X 0 = 0) :
      infraredFermiPhase p α X = ∏ j : Fin (n + 1), φ j.succ (X j.succ) := by
    rw [ultravioletFermiPhase_eq_prod]
    change (∏ j, φ j (X j)) = _
    rw [Fin.prod_univ_succ, hX, AddChar.map_zero_eq_one, one_mul]
  let X : Fin (n + 2) → HexCoord := fun j => R ((Fin.cons (α := fun _ => HexCoord) 0 (z γ)) j)
  change (∏ j, χ j (↑(e γ j) : HexCoord)) * (_ * infraredFermiPhase p α X) =
    ((∏ j, χ j (u j - v j)) * infraredFermiPhase p α (Fin.cons 0 u)) * _
  rw [hp X (by simp [X]), hp (Fin.cons 0 u) rfl]
  change (∏ j, χ j (↑(e γ j) : HexCoord)) * (_ * ∏ j, φ j.succ (R (z γ j))) =
    ((∏ j, χ j (u j - v j)) * (∏ j, φ j.succ (u j))) *
      ((∏ j, torusFirstStepImageTwist T y n q.1 j (γ j)) * _)
  have hφ (j : Fin (n + 1)) :
      φ j.succ (R (z γ j)) = φ j.succ (u j) * φ j.succ (R (γ j).val) := by
    rw [show z γ j = _ from infraredTorusImageEquiv_add Γ (q.2 j) (γ j), map_add,
      AddChar.map_add_eq_mul]
  simp_rw [he, AddChar.map_add_eq_mul, hφ, Finset.prod_mul_distrib]
  have hprod :
      (∏ j, χ j (R (γ j).val)) * (∏ j, φ j.succ (R (γ j).val)) =
        ∏ j, torusFirstStepImageTwist T y n q.1 j (γ j) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => hphase j (γ j)
  rw [← hprod, show finiteVolumeRelativeImageEquiv Γ (Fin (n + 1))
    (q.2, γ) = z γ from rfl]
  simp only [b, Bool.not_not]
  ring

set_option backward.isDefEq.respectTransparency false in
/-- Exact image identity for the ordered zero-jet rows of the corrected
moving first integration on the same torus and physical character. -/
theorem lastMode_movingFirstStepPeriodizedRow_eq_sameGridImage
    [LinearOrder FieldOccurrence] {Ξ : Type} [TopologicalSpace Ξ] {A : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ A.betaRange} {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) {ι : Type*} {C : FirstStepFamilyConstants}
    (D : FirstStepFamilyData ι C) (member : ι) (sites : ℕ ≃ HexCoord)
    (a c r : {x : ℝ // 0 < x}) (p : Fin 2 → ℝ × ℝ)
    (hp : ∀ ω ω', ω ≠ ω' → 2 * r.val < momentumTorusDistance (p ω) (p ω'))
    (hK : anchoredKernelNorm (movingFirstStepSignedKernel Q D L M 1 sites member) a c ≠ ⊤)
    (T : RGTorusShape) (y : Fin 3 → ℂ) (n : ℕ)
    (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n) (w : Fin (n + 2) → Fin 2) :
    let Γ := rgPeriodLattice T.basis
    let Λ := torusFirstStepModePeriodLattice T
    let b j := !q.1 j
    let α := ultravioletWordLabels id b w
    let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y)⁻¹
    let χ j := if b j.succ then (τ (w j.succ))⁻¹ else τ (w j.succ)
    let x j := torusFirstStepModeQuotientEquiv T (q.2 j)
    let u j := torusFirstStepModeCoordinates (infraredTorusImageEquiv Γ (q.2 j, 0))
    let v j := infraredTorusImageEquiv Λ (x j, 0)
    let V := (movingFirstStepPhysicalInteraction Q L M D member sites a c r p hp hK).toJetKernel
    V.periodizedRelativeRow Λ (n + 1) α (fun j => (χ j).compAddMonoidHom Λ.subtype) x =
      ((∏ j, χ j (u j - v j)) *
          infraredFermiPhase p (fun j => (α j).1) (Fin.cons 0 u)) *
        torusFirstStepImagePhysicalBulkRow T y (movingFirstStepSignedKernel Q D L M 1 sites member) n q := by
  intro Γ Λ b α τ χ x u v V
  have hval (z : Fin (n + 1) → HexCoord) :
      V.value (n + 2) α (Fin.cons 0 z) =
        initialEndpoint_orderedSupport (movingFirstStepSignedKernel Q D L M 1 sites member)
          (initialEndpoint_originalTuple (fun j => (α j).1) (fun j => -(Fin.cons (α := fun _ => HexCoord) 0 z) j)) *
            infraredFermiPhase p (fun j => (α j).1) (Fin.cons 0 z) := by
    let W := movingFirstStepPhysicalInteraction Q L M D member sites a c r p hp hK
    change W.toJetKernel.value (n + 2)
      (fun j => ((α j).1, JetMultiIndex.zero)) (Fin.cons 0 z) = _
    rw [W.toJetKernel_zeroJets _ (by omega)]
    rfl
  unfold JetKernel.periodizedRelativeRow
  simp_rw [hval]
  exact lastMode_ultravioletPeriodizedRow_eq_sameGridImage T y _ p n q w

end TiltedIsing.Impl.Transfer
