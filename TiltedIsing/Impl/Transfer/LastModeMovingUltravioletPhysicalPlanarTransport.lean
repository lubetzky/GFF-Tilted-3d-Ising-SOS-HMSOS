-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPhysicalPlanarChart
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSameGrid
import all TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPhysicalPlanarChart
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletBulkScaling
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSameGridGauge
import Mathlib.Tactic

/-! # Physical and reflected periodizations of the same planar input -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann
open scoped Classical ComplexConjugate

private theorem physicalPlanar_weight_phase
    (T : RGTorusShape) (y : Fin 3 → ℂ) (cut : TorusFirstStepCutoff)
    (r : {x : ℝ // 0 < x}) {k : ℕ} (b : Fin k → Bool)
    (hbal : (Finset.univ.filter (fun j => b j = true)).card =
      (Finset.univ.filter (fun j => b j = false)).card) :
    let Λ := torusFirstStepModePeriodLattice T
    let volume : ℂ := Fintype.card (HexCoord ⧸ Λ)
    let nsite : ℂ := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let fourier := lastModeFourierNormalization T
    let rB := r.val / Real.sqrt cut.cutoff.d.1
    let rW := r.val * Real.sqrt cut.cutoff.d.1
    let weight (b : Bool) := if b then volume * (fourier * (nsite⁻¹ * (rB : ℂ)⁻¹))
      else volume⁻¹ * (fourier⁻¹ * (volume * (torusFirstStepModeGauge y * (rW : ℂ)⁻¹)))
    let m := (Finset.univ.filter (fun j => b j = true)).card
    (∏ j, weight (b j)) * (r.val : ℂ) ^ k = (torusFirstStepModeGauge y) ^ m := by
  intro Λ volume nsite fourier rB rW weight m
  have hv : volume = nsite := congrArg (fun n : ℕ => (n : ℂ))
    (Fintype.card_congr (torusFirstStepModeQuotientEquiv T).toEquiv).symm
  have hn : nsite ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hf : fourier ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos_of_pos (Nat.cast_pos.mpr Fintype.card_pos)).ne'
  have hd := (Real.sqrt_pos_of_pos cut.cutoff.d.2).ne'
  have hr : (rB : ℂ) * (rW : ℂ) = (r.val : ℂ) * (r.val : ℂ) := by
    exact_mod_cast (show rB * rW = r.val * r.val by dsimp only [rB, rW]; field_simp)
  have hweights : weight true * weight false * ((r.val : ℂ) * (r.val : ℂ)) =
      torusFirstStepModeGauge y := by
    simp only [weight, ite_true, Bool.false_eq_true, ite_false, hv]
    have hr' : ((r.val : ℂ) * (r.val : ℂ)) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr r.property.ne') (Complex.ofReal_ne_zero.mpr r.property.ne')
    calc
      _ = (nsite * nsite⁻¹) * (fourier * fourier⁻¹) * (nsite⁻¹ * nsite) *
          (torusFirstStepModeGauge y * (((rB : ℂ)⁻¹ * (rW : ℂ)⁻¹) *
            ((r.val : ℂ) * (r.val : ℂ)))) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hn, mul_inv_cancel₀ hf, inv_mul_cancel₀ hn,
        one_mul, one_mul, one_mul, ← mul_inv, hr, inv_mul_cancel₀ hr', mul_one]
  have hnot (j : Fin k) : ¬ b j = true ↔ b j = false := by cases b j <;> simp
  have hk : m + m = k := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin k))) (fun j => b j = true)
    simp only [hnot, Finset.card_univ, Fintype.card_fin, ← hbal] at h
    exact h
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j => b j = true)]
  simp only [hnot]
  have ht : (∏ j ∈ Finset.univ.filter (fun j => b j = true), weight (b j)) = weight true ^ m := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun j hj => congrArg weight (Finset.mem_filter.mp hj).2
  have hw : (∏ j ∈ Finset.univ.filter (fun j => b j = false), weight (b j)) = weight false ^ m := by
    rw [show m = (Finset.univ.filter (fun j => b j = false)).card from hbal, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun j hj => congrArg weight (Finset.mem_filter.mp hj).2
  rw [ht, hw, ← hk, pow_add, ← mul_pow, ← mul_pow, ← mul_pow, hweights]

private theorem physicalPlanar_cancelGauge {G G' gauge phase weight u : ℂ} {m : ℕ}
    (hg : gauge ≠ 0) (hp : phase ≠ 0)
    (hphase : G' * phase * gauge = (-u) ^ m)
    (hweight : weight = u ^ m) :
    G⁻¹ * gauge⁻¹ * weight * phase⁻¹ = (-1 : ℂ) ^ m * (G⁻¹ * G') := by
  have hsign : (-1 : ℂ) ^ m * (G' * phase * gauge) = u ^ m := by
    rw [hphase, ← mul_pow]
    ring_nf
  rw [hweight, ← hsign]
  calc
    _ = ((-1 : ℂ) ^ m * (G⁻¹ * G')) * (gauge⁻¹ * gauge) * (phase * phase⁻¹) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hg, mul_inv_cancel₀ hp, mul_one, mul_one]

set_option backward.isDefEq.respectTransparency false in
/-- The physical ultraviolet row and the corrected moving interaction
use the same twist, with dual colours and positions in the moving chart. The field and gauge factors are explicit.
Each balanced word has a net factor of unit norm (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_ultravioletPhysicalPlanarRows_eq_sameGridPeriodization
    [LinearOrder FieldOccurrence] {Ξ : Type} [TopologicalSpace Ξ] {A : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ A.betaRange} {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) {ι : Type*} {C : FirstStepFamilyConstants}
    (D : FirstStepFamilyData ι C) (member : ι) (sites : ℕ ≃ HexCoord)
    (a c radius : {x : ℝ // 0 < x}) (p : Fin 2 → ℝ × ℝ)
    (hp : ∀ ω ω', ω ≠ ω' → 2 * radius.val < momentumTorusDistance (p ω) (p ω'))
    (hK : anchoredKernelNorm (movingFirstStepSignedKernel Q D L M 1 sites member) a c ≠ ⊤)
    (T : RGTorusShape) (y : Fin 3 → ℂ)
    (cut : TorusFirstStepCutoff) (r : {x : ℝ // 0 < x})
    (n : ℕ) (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n) (w : Fin (n + 2) → Fin 2)
    (hbal : (Finset.univ.filter (fun j => q.1 j = true)).card =
      (Finset.univ.filter (fun j => q.1 j = false)).card) :
    let Γ := rgPeriodLattice T.basis
    let Λ := torusFirstStepModePeriodLattice T
    let x j := -torusFirstStepModeQuotientEquiv T (q.2 j)
    let x' j := torusFirstStepModeQuotientEquiv T (q.2 j)
    let α := ultravioletWordLabels id q.1 w
    let α' := ultravioletWordLabels id (fun j => !q.1 j) w
    let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y)⁻¹
    let χ' j := if !q.1 j.succ then (τ (w j.succ))⁻¹ else τ (w j.succ)
    let u j := torusFirstStepModeCoordinates (infraredTorusImageEquiv Γ (q.2 j, 0))
    let v j := infraredTorusImageEquiv Λ (x' j, 0)
    let phase := (∏ j, χ' j (u j - v j)) *
      infraredFermiPhase p (fun j => (α' j).1) (Fin.cons 0 u)
    let G := ∏ j, finiteVolumeBBFLegGauge Λ τ (α j.succ).1 (x j)
    let gauge := ∏ j, torusFirstStepImageVertexPhase y (torusFirstStepImageLift Γ n q j, q.1 j)
    let volume : ℂ := Fintype.card (HexCoord ⧸ Λ)
    let nsite : ℂ := Fintype.card (HexCoord ⧸ Γ)
    let fourier := lastModeFourierNormalization T
    let rB := r.val / Real.sqrt cut.cutoff.d.1
    let rW := r.val * Real.sqrt cut.cutoff.d.1
    let weight (b : Bool) := if b then volume * (fourier * (nsite⁻¹ * (rB : ℂ)⁻¹))
      else volume⁻¹ * (fourier⁻¹ * (volume * (torusFirstStepModeGauge y * (rW : ℂ)⁻¹)))
    let factor := G⁻¹ * (∏ j, weight (q.1 j)) * gauge⁻¹ *
      (r.val : ℂ) ^ (n + 2) * phase⁻¹
    let V := (movingFirstStepPhysicalInteraction Q L M D member sites a c radius p hp hK).toJetKernel
    let G' := ∏ j, finiteVolumeBBFLegGauge Λ τ (α' j.succ).1 (x' j)
    let m := (Finset.univ.filter (fun j => q.1 j = true)).card
    factor = (-1 : ℂ) ^ m * (G⁻¹ * G') ∧ ‖factor‖ = 1 ∧
      lastMode_ultravioletPhysicalPlanarRows T y cut r.val p
        (movingFirstStepSignedKernel Q D L M r.val sites member) n α x =
      factor * V.periodizedRelativeRow Λ (n + 1) α'
        (fun j => (χ' j).compAddMonoidHom Λ.subtype) x' := by
  intro Γ Λ x x' α α' τ χ' u v phase G gauge volume nsite fourier rB rW weight factor V G' m
  have hper := lastMode_movingFirstStepPeriodizedRow_eq_sameGridImage
    Q L M D member sites a c radius p hp hK T y n q w
  dsimp only at hper
  change V.periodizedRelativeRow Λ (n + 1) α'
      (fun j => (χ' j).compAddMonoidHom Λ.subtype) x' =
    phase * torusFirstStepImagePhysicalBulkRow T y
      (movingFirstStepSignedKernel Q D L M 1 sites member) n q at hper
  have hτ (w : Fin 2) (z : HexCoord) : ‖τ w z‖ = 1 := by
    change ‖finiteVolumeJetChargeCharacter (jetBlackLabel w) (p w) z *
      (torusFirstStepOrientationCharacter y)⁻¹ z‖ = 1
    rw [norm_mul, AddChar.inv_apply', norm_inv, torusFirstStepOrientationCharacter_norm, inv_one, mul_one]
    exact Complex.norm_exp_I_mul_ofReal _
  have hχ (j : Fin (n + 1)) : ‖χ' j (u j - v j)‖ = 1 := by
    dsimp only [χ']
    split <;> simp only [AddChar.inv_apply', norm_inv, hτ, inv_one]
  have hphaseNorm : ‖phase‖ = 1 := by
    simp only [phase, norm_mul, norm_prod, hχ, Finset.prod_const_one, infraredFermiPhase_norm, one_mul]
  have hphase := norm_ne_zero_iff.mp (hphaseNorm.trans_ne one_ne_zero)
  have hG : ‖G‖ = 1 := by
    simp [G, norm_prod, finiteVolumeBBFLegGauge_norm Λ τ hτ]
  have hg : ‖gauge‖ = 1 := by
    simp only [gauge, norm_prod, torusFirstStepImageVertexPhase, norm_mul,
      torusFirstStepLocalGauge_norm, mul_one]
    apply Finset.prod_eq_one
    intro j _
    unfold torusFirstStepImageColourSign
    split <;> norm_num
  have hw := physicalPlanar_weight_norm (T := T) y cut r.val q.1 hbal
  change (∏ j, ‖weight (q.1 j)‖) = _ at hw
  have hgauge : gauge ≠ 0 := norm_ne_zero_iff.mp (hg.trans_ne one_ne_zero)
  refine ⟨?_, ?_, ?_⟩
  · have hc := lastMode_ultravioletSameGridRow_gaugeCancellation T y p n
      (torusFirstStepImageColourFlip q) w
    dsimp only at hc
    simp only [torusFirstStepImageColourFlip, Bool.not_not] at hc
    have hu : (fun j => torusFirstStepModeCoordinates (torusFirstStepImageLift Γ n q j)) =
        Fin.cons 0 u := by
      funext j
      refine Fin.cases ?_ (fun _ => rfl) j
      simp [torusFirstStepImageLift]
    have hlift : torusFirstStepImageLift Γ n (fun j => !q.1 j, q.2) =
        torusFirstStepImageLift Γ n q := rfl
    rw [hlift, hu] at hc
    change G' * phase * gauge = (∏ j, if !q.1 j then 1 else -torusFirstStepModeGauge y) at hc
    have hprod : (∏ j, if !q.1 j then 1 else -torusFirstStepModeGauge y) =
        (-torusFirstStepModeGauge y) ^ m := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j => q.1 j = true)]
      have ht : (∏ j ∈ Finset.univ.filter (fun j => q.1 j = true),
          if !q.1 j then 1 else -torusFirstStepModeGauge y) =
          (-torusFirstStepModeGauge y) ^ m := by
        rw [← Finset.prod_const]
        apply Finset.prod_congr rfl
        intro j hj
        rw [(Finset.mem_filter.mp hj).2]
        rfl
      have hf : (∏ j ∈ Finset.univ.filter (fun j => ¬ q.1 j = true),
          if !q.1 j then 1 else -torusFirstStepModeGauge y) = 1 := by
        apply Finset.prod_eq_one
        intro j hj
        have hj' := (Finset.mem_filter.mp hj).2
        cases he : q.1 j <;> simp_all
      rw [ht, hf, mul_one]
    rw [hprod] at hc
    have hpow := physicalPlanar_weight_phase T y cut r q.1 hbal
    have hcalc := physicalPlanar_cancelGauge (G := G) hgauge hphase hc hpow
    change G⁻¹ * (∏ j, weight (q.1 j)) * gauge⁻¹ * (r.val : ℂ) ^ (n + 2) * phase⁻¹ = _
    rw [← hcalc]
    ring
  · simp only [factor, norm_mul, norm_inv, norm_prod, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      hG, hg, hphaseNorm, inv_one, one_mul, mul_one, hw]
    rw [← mul_pow, inv_mul_cancel₀ (abs_ne_zero.mpr r.property.ne'), one_pow]
  · have hα : jetWordOrder α = 0 := by
      simp [α, jetWordOrder, ultravioletWordLabels, JetMultiIndex.order, JetMultiIndex.zero]
    have hq : ((fun j => decide ((α j).1.val % 2 = 0)),
        fun j => (torusFirstStepModeQuotientEquiv T).symm (-x j)) = q := by
      apply Prod.ext
      · funext j
        have hb (u : Fin 2) : (jetBlackLabel u).val % 2 = 0 := by simp [jetBlackLabel]
        have hw (u : Fin 2) : (jetWhiteLabel u).val % 2 ≠ 0 := by simp [jetWhiteLabel]
        cases h : q.1 j <;> simp [α, h, ultravioletWordLabels, hb, hw]
      · funext j
        simp [x]
    let normalize (q₀ : TorusFirstStepImageRow Γ n) :=
      if jetWordOrder α = 0 ∧
          (Finset.univ.filter (fun j => q₀.1 j = true)).card =
            (Finset.univ.filter (fun j => q₀.1 j = false)).card then
        G⁻¹ * (∏ j, weight (q₀.1 j)) *
          (∏ j, torusFirstStepImageVertexPhase y (torusFirstStepImageLift Γ n q₀ j, q₀.1 j))⁻¹ *
          torusFirstStepImagePhysicalBulkRow T y (movingFirstStepSignedKernel Q D L M r.val sites member) n q₀
      else 0
    change normalize ((fun j => decide ((α j).1.val % 2 = 0)),
      fun j => (torusFirstStepModeQuotientEquiv T).symm (-x j)) = _
    rw [hq, hper]
    simp only [normalize, hα, hbal, and_self, ite_true]
    rw [lastMode_movingPhysicalBulkRow_scale]
    let amp := torusFirstStepImagePhysicalBulkRow T y
      (movingFirstStepSignedKernel Q D L M 1 sites member) n q
    let f := G⁻¹ * (∏ j, weight (q.1 j)) * gauge⁻¹
    let R := (r.val : ℂ) ^ (n + 2)
    change f * (R * amp) = f * R * phase⁻¹ * (phase * amp)
    rw [mul_assoc (f * R) phase⁻¹, ← mul_assoc phase⁻¹ phase, inv_mul_cancel₀ hphase, one_mul]
    exact (mul_assoc f R amp).symm

end TiltedIsing.Impl.Transfer
