-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPhysicalSignedRows
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletUnbalancedRows
import all TiltedIsing.Impl.RG.JetKernelFiniteVolumeWeightGluing
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletChartCollisions
import Mathlib.Tactic

/-! # Transport of the full ultraviolet error to the reflected shell chart -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge
open scoped Classical ComplexConjugate ENNReal

private def ultravioletSignedLabelEquiv : Bool × Fin 2 ≃ Fin 4 where
  toFun u := if u.1 then jetBlackLabel u.2 else jetWhiteLabel u.2
  invFun a := (decide (a.val % 2 = 0), infraredLabelFlavor a)
  left_inv := by rintro ⟨b, w⟩; cases b <;> fin_cases w <;> rfl
  right_inv := by intro a; fin_cases a <;> rfl

set_option backward.isDefEq.respectTransparency false in
/-- The original-character ultraviolet error has the same weighted norm
as the reflected error against the full periodized planar interaction.
The actual and planar terms carry the same signed gauge multiplier
in every balanced row. Derivative and unequal-colour rows vanish
(§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_ultravioletPhysicalError_norm_eq_sameGrid
    [LinearOrder FieldOccurrence] {Ξ : Type} [TopologicalSpace Ξ] {A : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ A.betaRange} {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) {ι : Type*} {C : FirstStepFamilyConstants}
    (D : FirstStepFamilyData ι C) (member : ι) (sites : ℕ ≃ HexCoord)
    (a c radius : {x : ℝ // 0 < x}) (p : Fin 2 → ℝ × ℝ)
    (hp : ∀ ω ω', ω ≠ ω' → 2 * radius.val < momentumTorusDistance (p ω) (p ω'))
    (hK : anchoredKernelNorm (movingFirstStepSignedKernel Q D L M 1 sites member) a c ≠ ⊤)
    (T : RGTorusShape) (y : Fin 3 → ℂ)
    (cut : TorusFirstStepCutoff) (r : {x : ℝ // 0 < x}) {d : ℕ}
    (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (actual : Finset (Fin (2 * d)) → ℂ)
    (hactual : ∀ U, (U.filter (fun j => (out j).2 = true)).card ≠
      (U.filter (fun j => (out j).2 = false)).card → actual U = 0)
    (κ ρ s : ℝ) :
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y)⁻¹
    let x j := -torusFirstStepModeQuotientEquiv T (out j).1
    let x' j := -x j
    let b j := (out j).2
    let b' j := !b j
    let volume : ℂ := Fintype.card (HexCoord ⧸ Γ)
    let nsite : ℂ := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let f := lastModeFourierNormalization T
    let rB := r.val / Real.sqrt cut.cutoff.d.1
    let rW := r.val * Real.sqrt cut.cutoff.d.1
    let weight (v : Bool) := if v then volume * (f * (nsite⁻¹ * (rB : ℂ)⁻¹))
      else volume⁻¹ * (f⁻¹ * (volume * (torusFirstStepModeGauge y * (rW : ℂ)⁻¹)))
    let physical (U : Finset (Fin (2 * d))) :=
      actual U * ∏ j, weight (b (U.orderEmbOfFin rfl j))
    let reflected (U : Finset (Fin (2 * d))) :=
      (∏ j ∈ U, if b' j then (1 : ℂ) else -torusFirstStepModeGauge y) *
        ((r.val : ℂ)⁻¹ ^ U.card * actual U)
    let rows (u : Fin (2 * d) → Bool) (pos : Fin (2 * d) → HexCoord ⧸ Γ)
        (k : Finset (Fin (2 * d)) → ℂ) : FiniteVolumeJetRows Γ :=
      fun n => finiteVolumeBBFAlternatingRow Γ τ
        (lastModeUltravioletRelativeRows Γ τ
          (lastModeUltravioletMeanRows Γ (lastMode_ultravioletGroupedSiteRows u pos k)) n)
    let P := lastMode_ultravioletPhysicalPlanarRows T y cut r.val p
      (movingFirstStepSignedKernel Q D L M r.val sites member)
    let W := movingFirstStepPhysicalInteraction Q L M D member sites a c radius p hp hK
    let P' : FiniteVolumeJetRows Γ := fun n α z =>
      let phase j := ((if (α j.succ).1.val % 2 = 0 then (τ (infraredLabelFlavor (α j.succ).1))⁻¹
        else τ (infraredLabelFlavor (α j.succ).1)) : AddChar HexCoord ℂ).compAddMonoidHom Γ.subtype
      W.toJetKernel.periodizedRelativeRow Γ (n + 1) α phase z
    finiteVolumeJetRowNorm Γ (fun n α z => P n α z - rows b x physical n α z) κ ρ s =
      finiteVolumeJetRowNorm Γ (fun n α z => rows b' x' reflected n α z - P' n α z) κ ρ s := by
  intro Γ τ x x' b b' volume nsite f rB rW weight physical reflected rows P W P'
  let e := ultravioletSignedLabelEquiv
  let flip : JetLeg ≃ JetLeg :=
    (e.symm.trans ((Equiv.boolNot.prodCongr (Equiv.refl (Fin 2))).trans e)).prodCongr
      (Equiv.refl JetMultiIndex)
  let flipWord (n : ℕ) : (Fin (n + 2) → JetLeg) ≃ (Fin (n + 2) → JetLeg) :=
    Equiv.piCongrRight (fun _ => flip)
  have hord (n : ℕ) (α : Fin (n + 2) → JetLeg) :
      jetWordOrder (flipWord n α) = jetWordOrder α := rfl
  have hunit (v : Fin 3 → ℂ) (w : Fin 2) (z : HexCoord) :
      ‖finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter v)⁻¹ w z‖ = 1 := by
    change ‖finiteVolumeJetChargeCharacter (jetBlackLabel w) (p w) z *
      (torusFirstStepOrientationCharacter v)⁻¹ z‖ = 1
    rw [norm_mul, AddChar.inv_apply', norm_inv, torusFirstStepOrientationCharacter_norm, inv_one, mul_one]
    exact Complex.norm_exp_I_mul_ofReal _
  let out₀ := out.trans
    (((torusFirstStepModeQuotientEquiv T).trans (AddEquiv.neg (HexCoord ⧸ Γ))).toEquiv.prodCongr
      (Equiv.refl Bool))
  let out₁ := out₀.trans ((Equiv.neg _).prodCongr Equiv.boolNot)
  have hbprod (n : ℕ) (col : Fin (n + 2) → Bool) (w : Fin (n + 2) → Fin 2) :
      (fun j => decide (((ultravioletWordLabels id col w j).1).val % 2 = 0)) = col := by
    funext j
    cases h : col j <;> simp [ultravioletWordLabels, h, jetBlackLabel, jetWhiteLabel]
  have hbpart {n : ℕ} (col : Fin n → Bool) (w : Fin n → Fin 2) :
      InfraredBalancedLabels (fun j => (ultravioletWordLabels id col w j).1) ↔
        (Finset.univ.filter (fun j => col j = true)).card =
          (Finset.univ.filter (fun j => col j = false)).card := by
    unfold InfraredBalancedLabels
    have hb (j : Fin n) : ((ultravioletWordLabels id col w j).1.val % 2 = 0) ↔ col j = true := by
      cases he : col j <;> simp [ultravioletWordLabels, he, jetBlackLabel, jetWhiteLabel]
    have hw (j : Fin n) : ((ultravioletWordLabels id col w j).1.val % 2 = 1) ↔ col j = false := by
      cases he : col j <;> simp [ultravioletWordLabels, he, jetBlackLabel, jetWhiteLabel]
    simp only [hb, hw]
  have hnotTrue (v : Bool) : ((!v) = true) ↔ v = false := by cases v <;> decide
  have hnotFalse (v : Bool) : ((!v) = false) ↔ v = true := by cases v <;> decide
  have hpoint (n : ℕ) (α : Fin (n + 2) → JetLeg) (z : Fin (n + 1) → HexCoord ⧸ Γ) :
      ‖P n α z - rows b x physical n α z‖ =
        ‖rows b' x' reflected n (flipWord n α) (fun j => -z j) - P' n (flipWord n α) (fun j => -z j)‖ := by
    by_cases h0 : jetWordOrder α = 0
    swap
    · have h' : jetWordOrder (flipWord n α) ≠ 0 := (hord n α) ▸ h0
      have hd : ¬ ∀ j, ((flipWord n α) j).2 = JetMultiIndex.zero := fun hd =>
        h' (by simp [jetWordOrder, hd, JetMultiIndex.order, JetMultiIndex.zero])
      have hP : P n α z = 0 := by simp [P, lastMode_ultravioletPhysicalPlanarRows, h0]
      have hP' : P' n (flipWord n α) (fun j => -z j) = 0 := by
        simp [P', JetKernel.periodizedRelativeRow, finiteVolumeRelativePeriodization,
          RenormalizedQuasiparticleInteraction.toJetKernel, hd]
      rw [hP, hP', show rows b x physical n α z = 0 from
        ultravioletGroupedAlternatingRow_eq_zero_of_order_ne_zero Γ τ b x physical n α z h0,
        show rows b' x' reflected n (flipWord n α) (fun j => -z j) = 0 from
          ultravioletGroupedAlternatingRow_eq_zero_of_order_ne_zero Γ τ b' x' reflected n _ (fun j => -z j) h']
    let col j := (e.symm (α j).1).1
    let w j := (e.symm (α j).1).2
    have hα : ultravioletWordLabels id col w = α := by
      funext j
      apply Prod.ext
      · exact e.apply_symm_apply (α j).1
      · symm
        apply (JetMultiIndex.order_eq_zero_iff _).mp
        have h := Finset.single_le_sum (f := fun i => (α i).2.order)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        change (∑ i, (α i).2.order) = 0 at h0
        omega
    have hflip : flipWord n α = ultravioletWordLabels id (fun j => !col j) w := by
      rw [← hα]
      funext j
      apply Prod.ext
      · change e ((Equiv.boolNot.prodCongr (Equiv.refl (Fin 2)))
          (e.symm (e (col j, w j)))) = e (!col j, w j)
        rw [e.symm_apply_apply]
        rfl
      · rfl
    by_cases hbal : (Finset.univ.filter (fun j => col j = true)).card =
        (Finset.univ.filter (fun j => col j = false)).card
    · let q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n :=
        (col, fun j => (torusFirstStepModeQuotientEquiv T).symm (-z j))
      have hz : (fun j => -torusFirstStepModeQuotientEquiv T (q.2 j)) = z := by funext j; simp [q]
      have hplan := lastMode_ultravioletPhysicalPlanarRows_eq_sameGridPeriodization
        Q L M D member sites a c radius p hp hK T y cut r n q w hbal
      dsimp only at hplan
      have hzj (j : Fin (n + 1)) : -torusFirstStepModeQuotientEquiv T (q.2 j) = z j :=
        congrFun hz j
      have hz' : (fun j => torusFirstStepModeQuotientEquiv T (q.2 j)) =
          fun j => -z j := by funext j; simpa only [neg_neg] using congrArg Neg.neg (hzj j)
      rw [hz, hz'] at hplan
      simp_rw [hzj] at hplan
      simp_rw [congrFun hz'] at hplan
      have htor := lastMode_ultravioletSameGridAlternatingRows_eq_physical
        T y cut r b x actual τ τ (hunit y) (hunit y) n col w z hbal
      dsimp only at htor
      rw [← hplan.1] at htor
      rw [hflip, ← hα]
      let a' := ultravioletWordLabels id (fun j => !col j) w
      let χ (j : Fin (n + 1)) := ((if !col j.succ then (τ (w j.succ))⁻¹ else τ (w j.succ)) :
        AddChar HexCoord ℂ).compAddMonoidHom Γ.subtype
      have hχ (j : Fin (n + 1)) :
          ((if (a' j.succ).1.val % 2 = 0 then (τ (infraredLabelFlavor (a' j.succ).1))⁻¹
            else τ (infraredLabelFlavor (a' j.succ).1)) : AddChar HexCoord ℂ).compAddMonoidHom
              Γ.subtype = χ j := by
        have hb (v : Fin 2) : infraredLabelFlavor (jetBlackLabel v) = v := by fin_cases v <;> rfl
        have hw (v : Fin 2) : infraredLabelFlavor (jetWhiteLabel v) = v := by fin_cases v <;> rfl
        have hp (v : Fin 2) : (jetBlackLabel v).val % 2 = 0 := by simp [jetBlackLabel]
        have hn (v : Fin 2) : (jetWhiteLabel v).val % 2 ≠ 0 := by simp [jetWhiteLabel]
        cases he : col j.succ <;> simp [a', χ, ultravioletWordLabels, he, hb, hw, hp, hn]
      have hP' : P' n a' (fun j => -z j) = W.toJetKernel.periodizedRelativeRow Γ (n + 1) a' χ (fun j => -z j) := by
        dsimp only [P']
        simp_rw [hχ]
      change ‖P n (ultravioletWordLabels id col w) z - _‖ = ‖rows b' x' reflected n a' (fun j => -z j) - P' n a' (fun j => -z j)‖
      have hPlanar := hplan.2.2
      change P n (ultravioletWordLabels id col w) z = _ at hPlanar
      change rows b x physical n (ultravioletWordLabels id col w) z =
        _ * rows b' x' reflected n a' (fun j => -z j) at htor
      rw [hP', hPlanar, htor, ← mul_sub, norm_mul, hplan.2.1, one_mul, norm_sub_rev]
    · have hα' : ¬ InfraredBalancedLabels (fun j => (flipWord n α j).1) := by
        rw [hflip, hbpart]
        simpa only [hnotTrue, hnotFalse] using (Ne.symm hbal)
      have hP' : P' n (flipWord n α) (fun j => -z j) = 0 := by
        simp [P', JetKernel.periodizedRelativeRow, finiteVolumeRelativePeriodization,
          RenormalizedQuasiparticleInteraction.toJetKernel, RenormalizedQuasiparticleInteraction.kernel,
          W.balanced _ _ hα']
      have hc : (fun j => decide ((α j).1.val % 2 = 0)) = col := hα ▸ hbprod n col w
      have hP : P n α z = 0 := by
        unfold P lastMode_ultravioletPhysicalPlanarRows
        dsimp only
        apply ite_eq_right
        intro h
        apply hbal
        have hf (v : Bool) :
            (Finset.univ.filter (fun j => decide ((α j).1.val % 2 = 0) = v)) =
              (Finset.univ.filter (fun j => col j = v)) :=
          congrArg (fun b : Fin (n + 2) → Bool => Finset.univ.filter (fun j => b j = v)) hc
        exact (congrArg Finset.card (hf true)).symm.trans (h.2.trans (congrArg Finset.card (hf false)))
      have hp : rows b x physical n α z = 0 := by
        rw [← hα]
        exact lastMode_ultravioletAlternatingRow_zero_of_unbalanced Γ τ out₀ physical col w z
          (fun U hU => by simp only [physical, hactual U hU, zero_mul]) hbal
      have hr : rows b' x' reflected n (flipWord n α) (fun j => -z j) = 0 := by
        rw [hflip]
        apply lastMode_ultravioletAlternatingRow_zero_of_unbalanced Γ τ out₁ reflected
        · intro U hU
          have hU' : (U.filter (fun j => (out j).2 = true)).card ≠
              (U.filter (fun j => (out j).2 = false)).card := by
            change (U.filter (fun j => (!((out j).2)) = true)).card ≠
              (U.filter (fun j => (!((out j).2)) = false)).card at hU
            exact (by simpa only [hnotTrue, hnotFalse] using (Ne.symm hU))
          simp only [reflected, hactual U hU', mul_zero]
        · simpa only [hnotTrue, hnotFalse] using (Ne.symm hbal)
      rw [hP, hP', hp, hr]
  unfold finiteVolumeJetRowNorm
  refine tsum_congr fun n => congrArg (fun v =>
    ENNReal.ofReal (ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) *
      (((n + 2).factorial : ℝ≥0∞)⁻¹ * v)) ?_
  conv_rhs => rw [← (flipWord n).tsum_eq]
  refine tsum_congr fun α => congrArg ENNReal.ofReal ?_
  let e : Equiv.Perm (Fin (n + 1) → HexCoord ⧸ Γ) :=
    Equiv.piCongrRight fun _ => Equiv.neg _
  conv_rhs => rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro z _
  have hd : finiteVolumeJetDiameter Γ (Fin.cons 0 (fun j => -z j)) =
      finiteVolumeJetDiameter Γ (Fin.cons 0 z) := by
    have hz : (Fin.cons 0 (fun j => -z j) : Fin (n + 2) → HexCoord ⧸ Γ) =
        fun j => -(Fin.cons (α := fun _ => HexCoord ⧸ Γ) 0 z) j := by
      funext j
      exact Fin.cases (by simp) (fun _ => rfl) j
    rw [hz]
    unfold finiteVolumeJetDiameter
    congr 1
    apply Finset.sup_congr rfl
    intro ij _
    let u := (Fin.cons (α := fun _ => HexCoord ⧸ Γ) 0 z) ij.1
    let v := (Fin.cons (α := fun _ => HexCoord ⧸ Γ) 0 z) ij.2
    change (finiteVolumeJetDistance Γ (-u - -v)).toNNReal =
      (finiteVolumeJetDistance Γ (u - v)).toNNReal
    rw [show -u - -v = -(u - v) by abel, finiteVolumeJetDistance_neg]
  have he : e z = fun j => -z j := rfl
  rw [he, hpoint, hord, hd]

end TiltedIsing.Impl.Transfer
