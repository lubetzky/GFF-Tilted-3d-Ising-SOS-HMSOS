-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointLiftedShellRows
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSiteFields
public import TiltedIsing.Impl.Transfer.WitnessFirstIntegrationNorm
public import TiltedIsing.Impl.Transfer.WitnessEndpointShellGroupedRows
public import TiltedIsing.Impl.Transfer.WitnessEndpointVacuumAnchored
import TiltedIsing.Impl.Transfer.WitnessEndpointAbsoluteAlternating
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletChartNormalization
import Mathlib.Tactic

/-! # Lifted atoms in the actual retimed endpoint input -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge
open scoped Classical ENNReal

private theorem witnessEndpoint_negatedPositionWeight {m : ℕ}
    (z : Fin m → HexCoord) (κ s : ℝ) :
    jetPositionWeight κ s (fun j => -z j) = jetPositionWeight κ s z := by
  have hd : jetPositionDiameter (fun j => -z j) = jetPositionDiameter z := by
    unfold jetPositionDiameter
    apply Finset.sup_congr rfl
    intro ij _
    apply NNReal.eq
    change ‖rgIntegerDisplacement (-z ij.1 - -z ij.2)‖ =
      ‖rgIntegerDisplacement (z ij.1 - z ij.2)‖
    have h (x : HexCoord) : rgIntegerDisplacement (-x) = -rgIntegerDisplacement x := by
      ext <;> simp [rgIntegerDisplacement]
    have hsub : -z ij.1 - -z ij.2 = -(z ij.1 - z ij.2) := by abel
    rw [hsub, h, norm_neg]
  simp only [jetPositionWeight, hd]

private theorem witnessEndpoint_reflectedColourPhase
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (b : Bool) (w : Fin 2) (x : HexCoord) :
    witnessEndpointFlavourPhase p θ
        (if b then jetBlackLabel w else jetWhiteLabel w, JetMultiIndex.zero) (-x) =
      witnessEndpointFlavourPhase p θ
        (if b then jetWhiteLabel w else jetBlackLabel w, JetMultiIndex.zero) x := by
  have hB : infraredLabelFlavor (jetBlackLabel w) = w := by fin_cases w <;> decide
  have hW : infraredLabelFlavor (jetWhiteLabel w) = w := by fin_cases w <;> decide
  have hBeven : (jetBlackLabel w).val % 2 = 0 := by simp [jetBlackLabel]
  have hWodd : ¬ (jetWhiteLabel w).val % 2 = 0 := by simp [jetWhiteLabel]
  cases b <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, witnessEndpointFlavourPhase, hB, hW,
      hBeven, hWodd, AddChar.inv_apply', AddChar.map_neg_eq_inv, inv_inv]

private theorem witnessEndpoint_absoluteMass_le_pivotMass
    {n : ℕ} (row : (Fin n → JetLeg × HexCoord) → ℂ) (pin : Fin n)
    (anchor : HexCoord) (κ ℓ s : ℝ) (hκ : 0 ≤ κ) (hℓ : 0 ≤ ℓ) (hs : 0 < s) :
    let W (z : Fin n → JetLeg × HexCoord) := (s ^ 2)⁻¹ *
      (jetPositionWeight (κ + ℓ) s (fun j => (z j).2 - (z pin).2) *
        jetKernelOneStepLineWeight κ s (anchor - (z pin).2)) * ‖row z‖
    let U (α : Fin n → JetLeg) (x : Fin n → HexCoord) :=
      if ∀ j, (α j).2 = JetMultiIndex.zero then row (fun j => (α j, x j)) else 0
    Summable W →
    (∑' z : Fin n → JetLeg × HexCoord, ENNReal.ofReal
      (jetPositionWeight κ s (fun j => (z j).2) * s ^ jetWordOrder (fun j => (z j).1) *
        ‖jetKernelOneStepAlternating U (fun j => (z j).1) (fun j => (z j).2)‖)) ≤
      ENNReal.ofReal (s ^ 2 * ∑' z, W z) := by
  intro W U hsum
  have hnonneg z : 0 ≤ s ^ 2 * W z := by
    dsimp [W, jetPositionWeight, jetKernelOneStepLineWeight]
    positivity
  refine (witnessEndpoint_absoluteAlternatingMass_le U κ s hs.le).trans ?_
  rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg hnonneg (hsum.mul_left (s ^ 2))]
  apply ENNReal.tsum_le_tsum
  intro z
  apply ENNReal.ofReal_le_ofReal
  have hW : s ^ 2 * W z = jetPositionWeight (κ + ℓ) s (fun j => (z j).2) *
      jetKernelOneStepLineWeight κ s (anchor - (z pin).2) * ‖row z‖ := by
    have he : jetPositionWeight (κ + ℓ) s (fun j => (z j).2 - (z pin).2) =
        jetPositionWeight (κ + ℓ) s (fun j => (z j).2) := by
      simp only [sub_eq_add_neg, jetPositionWeight, jetPositionDiameter_translate]
    dsimp only [W]
    rw [he]
    field_simp [hs.ne']
  rw [hW]
  by_cases h : ∀ j, (z j).1.2 = JetMultiIndex.zero
  · have horder : jetWordOrder (fun j => (z j).1) = 0 := by
      simp [jetWordOrder, h, JetMultiIndex.order, JetMultiIndex.zero]
    have hU : U (fun j => (z j).1) (fun j => (z j).2) = row z := ite_eq_left h
    rw [hU, horder, pow_zero, mul_one]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hℓ) (Real.sqrt_nonneg _))).trans ?_
    exact le_mul_of_one_le_right (Real.exp_pos _).le
      (Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _)))
  · have hU : U (fun j => (z j).1) (fun j => (z j).2) = 0 := ite_eq_right h
    rw [hU, norm_zero, mul_zero]
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (norm_nonneg _)

/-- The absolute lift phase converts a planar endpoint row to quotient
Fourier coordinates. Removing it leaves the absolute row mass unchanged. -/
@[expose] noncomputable def witnessEndpointAbsoluteLiftPhase {m : ℕ}
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ)
    (z : Fin m → JetLeg × HexCoord) : ℂ :=
  ∏ j, witnessEndpointFlavourPhase p θ (z j).1 (z j).2

private theorem witnessEndpointAbsoluteLiftPhase_norm {m : ℕ}
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (z : Fin m → JetLeg × HexCoord) :
    ‖witnessEndpointAbsoluteLiftPhase p θ z‖ = 1 := by
  simp only [witnessEndpointAbsoluteLiftPhase, norm_prod, witnessEndpointFlavourPhase_norm p θ hθ,
    Finset.prod_const_one]

set_option backward.isDefEq.respectTransparency false in
/-- Lift the actual marked grid polynomial used in the compensated
prefix to marked trees. The colour reversal and position reflection
of `lastModeSpatialGridMap_word` preserve the phase-weighted coefficient
and the anchored mass, including the scalar term. After removing the
absolute lift phases, the same rows satisfy the factorial-normalized
input bound for the planar marked contractions (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_causalGridLiftedAtoms_of_anchoredNorm
    {T : RGTorusShape} {d m : ℕ} (y : Fin 3 → ℂ) (cut : TorusFirstStepCutoff)
    (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin m ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (p : Fin 2 → ℝ × ℝ) (Q : Algebra d) (hbal : SpatialKernelColourBalanced out Q)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (r : HexCoord)
    (hr : (r : HexCoord ⧸ rgPeriodLattice T.basis) = x.1)
    (base : Fin (2*d) → HexCoord)
    (hbase : ∀ j, (base j : HexCoord ⧸ rgPeriodLattice T.basis) = (out j).1)
    (a c₀ c₁ κ ℓ s : ℝ) (hc₁ : 0 ≤ c₁) (hc : 2 * c₁ ≤ c₀)
    (hκ : 0 ≤ κ) (hℓ : 0 ≤ ℓ) (hs : 0 < s)
    (ha : (2 * κ + ℓ) * Real.sqrt s ≤ a) :
    let rB := 1 / Real.sqrt cut.cutoff.d.1
    let rW := Real.sqrt cut.cutoff.d.1
    let Γ := torusFirstStepModePeriodLattice T
    let R := torusFirstStepModeCoordinates
    let θ := (torusFirstStepOrientationCharacter y)⁻¹
    let τ := finiteVolumeBBFFlavorTwist p θ
    let label (j : Fin (2*d)) (w : Fin 2) : JetLeg :=
      (if (out j).2 then jetBlackLabel w else jetWhiteLabel w, JetMultiIndex.zero)
    let volume : ℂ := Fintype.card (HexCoord ⧸ Γ)
    let n : ℂ := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let f := lastModeFourierNormalization T
    let scale j := if (out j).2 then volume * (f * (n⁻¹ * (rB : ℂ)⁻¹))
      else volume⁻¹ * (f⁻¹ * (volume * (torusFirstStepModeGauge y * (rW : ℂ)⁻¹)))
    let coeff := fun S => (monomialBasis d).coord S Q
    ∃ (lift : ∀ S : Finset (Fin (2*d)), S → HexCoord)
      (amp : ∀ S : Finset (Fin (2*d)), (S → Fin 2) → ℂ),
      (∀ S j, (lift S j : HexCoord ⧸ Γ) = -torusFirstStepModeQuotientEquiv T (out j.val).1) ∧
      (∀ (S : Finset (Fin (2*d))) (w : S → Fin 2), (∏ j : S, witnessEndpointFlavourPhase p θ (label j.val (w j))
        (lift S j - -R (base j.val))) * amp S w = (∏ j : S, scale j.val) * coeff S) ∧
      (ExteriorAlgebra.map (lastModeSpatialGridMap y rB rW out grid p) Q =
        ∑ S : Finset (Fin (2*d)), ∑ w : S → Fin 2,
          ((∏ j : S, witnessEndpointFlavourPhase p θ
            (label j.val (w j)) (lift S j - -R (base j.val))) * amp S w) •
          ExteriorAlgebra.ιMulti ℂ S.card (fun k => let j := S.orderIsoOfFin rfl k
            let α := label j.val (w j)
            finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid)
              α.1 α.2 (lift S j : HexCoord ⧸ Γ))) ∧
      let I (k : Fin (2*d)) := Σ S : {S : Finset (Fin (2*d)) // S.card = k.val + 1},
        S.val → Fin 2
      let slot (k : Fin (2*d)) (i : I k) (j : Fin (k.val + 1)) :=
        i.1.val.orderIsoOfFin i.1.property j
      let qword (k : Fin (2*d)) (i : I k) (j : Fin (k.val + 1)) :=
        (label (slot k i j).val (i.2 (slot k i j)),
          -torusFirstStepModeQuotientEquiv T (out (slot k i j).val).1)
      let X (k : Fin (2*d)) := Fin (k.val + 1) → JetLeg × HexCoord
      let project (k : Fin (2*d)) (v : X k) := fun j => ((v j).1, ((v j).2 : HexCoord ⧸ Γ))
      let W (pivot : (k : Fin (2*d)) → Fin (k.val + 1)) (k : Fin (2*d)) (v : X k) :=
        (s ^ 2)⁻¹ * (jetPositionWeight (κ + ℓ) s (fun j => (v j).2 - (v (pivot k)).2) *
          jetKernelOneStepLineWeight κ s (-R r - (v (pivot k)).2))
      ∃ row : (k : Fin (2*d)) → X k → ℂ,
        (∀ k z, HasSum (fun v : {v : X k // project k v = z} => row k v.val)
            (∑ i : I k, if qword k i = z then (∏ j : i.1.val, scale j.val) * coeff i.1.val else 0) ∧
          Summable (fun v : {v : X k // project k v = z} => ‖row k v.val‖)) ∧
        (∀ pivot, (∀ k, Summable (fun v => W pivot k v * ‖row k v‖)) ∧
          ‖coeff ∅‖ + ∑ k : Fin (2*d), (s ^ 2 * c₁ ^ (k.val + 1)) *
            (∑' v, W pivot k v * ‖row k v‖) ≤ singleInsertionNorm out a c₀ x Q) ∧
        let U (k : Fin (2*d)) (α : Fin (k.val + 1) → JetLeg) (x : Fin (k.val + 1) → HexCoord) :=
          if ∀ j, (α j).2 = JetMultiIndex.zero then row k (fun j => (α j, x j)) else 0
        ENNReal.ofReal ‖coeff ∅‖ + ∑ k : Fin (2*d), ENNReal.ofReal (c₁ ^ (k.val + 1)) *
          (∑' v : X k, ENNReal.ofReal (jetPositionWeight κ s (fun j => (v j).2) *
            s ^ jetWordOrder (fun j => (v j).1) *
              ‖jetKernelOneStepAlternating (U k) (fun j => (v j).1) (fun j => (v j).2)‖)) ≤
          ENNReal.ofReal (singleInsertionNorm out a c₀ x Q) ∧
        ∃ planar : (k : Fin (2*d)) → X k → ℂ,
          (∀ k v, ‖planar k v‖ = ‖row k v‖) ∧
          (∀ k z, HasSum (fun v : {v : X k // project k v = z} =>
              witnessEndpointAbsoluteLiftPhase p θ v.val * planar k v.val)
              (∑ i : I k, if qword k i = z then
                (∏ j : i.1.val, scale j.val) * coeff i.1.val else 0)) ∧
          let P (k : Fin (2*d)) (α : Fin (k.val + 1) → JetLeg) (x : Fin (k.val + 1) → HexCoord) :=
            if ∀ j, (α j).2 = JetMultiIndex.zero then planar k (fun j => (α j, x j)) else 0
          let raw := witnessEndpointExteriorRowsRaw (fun k => jetKernelOneStepAlternating (P k))
          ∀ R : ℝ, 0 ≤ R → R ≤ c₁ →
            (∑' k : ℕ, ENNReal.ofReal (R ^ (k + 2)) * witnessEndpointAbsoluteDegreeMass raw κ s (k + 2)) ≤
              ENNReal.ofReal (singleInsertionNorm out a c₀ x Q) := by
  intro rB rW Γ R θ τ label volume n f scale coeff
  have hθ (x : HexCoord) : ‖θ x‖ = 1 := by
    simp [θ, torusFirstStepOrientationCharacter_norm]
  obtain ⟨u, amp, hu, hphase, hmass⟩ :=
    witnessEndpoint_modeShellAtoms_of_anchoredNorm out x r hr base hbase
      p θ hθ Q a c₀ c₁ κ ℓ s hc₁ hc hκ hℓ hs.le ha
  let lift (S : Finset (Fin (2*d))) (j : S) := -u S j
  have hproj (S : Finset (Fin (2*d))) (j : S) :
      (lift S j : HexCoord ⧸ Γ) = -torusFirstStepModeQuotientEquiv T (out j.val).1 := by
    change QuotientAddGroup.mk' Γ (-u S j) = _
    rw [map_neg]
    exact congrArg Neg.neg (hu S j)
  have hcoeff (S : Finset (Fin (2*d))) (w : S → Fin 2) :
      (∏ j : S, witnessEndpointFlavourPhase p θ (label j.val (w j))
        (lift S j - -R (base j.val))) * amp S w = coeff S := by
    convert hphase S w using 2
    apply Finset.prod_congr rfl
    intro j _
    rw [show lift S j - -R (base j.val) = -(u S j - R (base j.val)) by
      dsimp only [lift]
      abel]
    exact witnessEndpoint_reflectedColourPhase p θ (out j.val).2 (w j) _
  let amp' (S : Finset (Fin (2*d))) (w : S → Fin 2) := (∏ j : S, scale j.val) * amp S w
  have hnorm (S : Finset (Fin (2*d))) (w : S → Fin 2) : ‖amp' S w‖ = ‖amp S w‖ := by
    by_cases h : coeff S = 0
    · have hp : (∏ j : S, witnessEndpointFlavourPhase p θ
          (label j.val (w j)) (lift S j - -R (base j.val))) ≠ 0 := by
        apply Finset.prod_ne_zero_iff.mpr
        intro j _
        exact ((witnessEndpointFlavourPhase p θ (label j.val (w j))).val_isUnit _).ne_zero
      have hz := (mul_eq_zero.mp ((hcoeff S w).trans h)).resolve_left hp
      simp [amp', hz]
    · let e := (S.orderIsoOfFin (rfl : S.card = S.card)).toEquiv
      have hscale := lastMode_ultravioletWordScale_norm y cut 1 out S (hbal S h)
      have hprod : (∏ j : S, ‖scale j.val‖) = 1 := by
        rw [← Equiv.prod_comp e (fun j : S => ‖scale j.val‖)]
        change (∏ i : Fin S.card, ‖scale (S.orderEmbOfFin rfl i)‖) = 1
        simpa only [abs_one, inv_one, one_pow, one_mul] using hscale
      simp only [amp', norm_mul, norm_prod, hprod, one_mul]
  have hphase' (S : Finset (Fin (2*d))) (w : S → Fin 2) :
      (∏ j : S, witnessEndpointFlavourPhase p θ (label j.val (w j))
        (lift S j - -R (base j.val))) * amp' S w = (∏ j : S, scale j.val) * coeff S := by
    dsimp only [amp']
    rw [mul_left_comm, hcoeff]
  refine ⟨lift, amp', hproj, hphase', ?_, ?_⟩
  · let φ := lastModeSpatialGridMap y rB rW out grid p
    calc
      _ = ∑ S : Finset (Fin (2*d)), coeff S • ExteriorAlgebra.map φ (monomialBasis d S) := by
        have h := congrArg (ExteriorAlgebra.map φ) ((monomialBasis d).sum_repr Q).symm
        simpa only [map_sum, map_smul, coeff, Module.Basis.coord_apply] using h
      _ = _ := by
        apply Finset.sum_congr rfl
        intro S _
        let e := (S.orderIsoOfFin (rfl : S.card = S.card)).toEquiv
        have hb : monomialBasis d S =
            ExteriorAlgebra.ιMulti ℂ S.card (fun i => (Pi.single (e i).val 1 : GeneratorSpace d)) := by
          rw [monomialBasis, ExteriorAlgebra.basis_apply_ofCard _ (rfl : S.card = S.card)]
          simp only [← Pi.basisFun_apply]
          rfl
        rw [hb]
        have hw := lastModeSpatialGridMap_word y rB rW out grid p (fun i : Fin S.card => (e i).val)
        change ExteriorAlgebra.map φ _ = _ at hw
        rw [hw, smul_smul, Finset.smul_sum]
        let E : (Fin S.card → Fin 2) ≃ (S → Fin 2) := Equiv.arrowCongr e (Equiv.refl _)
        rw [← E.sum_comp]
        apply Finset.sum_congr rfl
        intro w _
        change (coeff S * ∏ i : Fin S.card, scale (e i).val) • _ = _
        have hfactor :
            (∏ j : S, witnessEndpointFlavourPhase p θ (label j.val (E w j))
              (lift S j - -R (base j.val))) * amp' S (E w) =
              coeff S * ∏ i : Fin S.card, scale (e i).val := by
          rw [hphase', Equiv.prod_comp e (fun j : S => scale j.val), mul_comm]
        rw [hfactor]
        apply congrArg (fun v => (coeff S * ∏ i : Fin S.card, scale (e i).val) •
          ExteriorAlgebra.ιMulti ℂ S.card v)
        funext k
        have he : E w (e k) = w k := by simp [E]
        change finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid)
          (label (e k).val (w k)).1 JetMultiIndex.zero
          (-torusFirstStepModeQuotientEquiv T (out (e k).val).1) =
          finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid)
            (label (e k).val (E w (e k))).1 JetMultiIndex.zero (lift S (e k) : HexCoord ⧸ Γ)
        rw [he, hproj]
  · intro I slot qword X project W
    have hdiff (a b : HexCoord) : -a - -b = -(a - b) := by abel
    obtain ⟨row, hrows, hrowMass⟩ :=
      witnessEndpoint_groupedRows_of_atoms Γ (2*d) p θ hθ label
        (fun j => -torusFirstStepModeQuotientEquiv T (out j).1)
        (fun j => -R (base j)) (-R r) κ ℓ s c₁ (singleInsertionNorm out a c₀ x Q - ‖coeff ∅‖)
        hs hc₁ lift amp' (fun S => (∏ j : S, scale j.val) * coeff S) hproj hphase'
        (fun pick => by
          apply le_sub_iff_add_le.mpr
          rw [add_comm]
          simpa only [hnorm, lift, hdiff, witnessEndpoint_negatedPositionWeight,
            jetKernelOneStepLineWeight_neg] using hmass pick)
    have hM (pivot : (k : Fin (2*d)) → Fin (k.val + 1)) :
        ‖coeff ∅‖ + ∑ k : Fin (2*d), (s ^ 2 * c₁ ^ (k.val + 1)) *
          (∑' v, W pivot k v * ‖row k v‖) ≤ singleInsertionNorm out a c₀ x Q := by
      rw [add_comm ‖coeff ∅‖]
      exact le_sub_iff_add_le.mp (hrowMass pivot).2
    refine ⟨row, hrows, fun pivot => ⟨(hrowMass pivot).1, hM pivot⟩, ?_⟩
    intro U
    let pivot (k : Fin (2*d)) : Fin (k.val + 1) := 0
    let B (k : Fin (2*d)) := ∑' v, W pivot k v * ‖row k v‖
    have hB (k : Fin (2*d)) : 0 ≤ B k := by
      apply tsum_nonneg
      intro v
      dsimp [W, jetPositionWeight, jetKernelOneStepLineWeight]
      positivity
    have habs (F : (k : Fin (2*d)) → X k → ℂ) (hF : ∀ k v, ‖F k v‖ = ‖row k v‖) :
        let P (k : Fin (2*d)) (α : Fin (k.val + 1) → JetLeg) (x : Fin (k.val + 1) → HexCoord) :=
          if ∀ j, (α j).2 = JetMultiIndex.zero then F k (fun j => (α j, x j)) else 0
        ENNReal.ofReal ‖coeff ∅‖ + ∑ k : Fin (2*d), ENNReal.ofReal (c₁ ^ (k.val + 1)) *
          (∑' v : X k, ENNReal.ofReal (jetPositionWeight κ s (fun j => (v j).2) *
            s ^ jetWordOrder (fun j => (v j).1) *
              ‖jetKernelOneStepAlternating (P k) (fun j => (v j).1) (fun j => (v j).2)‖)) ≤
          ENNReal.ofReal (singleInsertionNorm out a c₀ x Q) := by
      intro P
      have hSummable (k : Fin (2*d)) : Summable (fun v => W pivot k v * ‖F k v‖) := by
        simpa only [hF] using (hrowMass pivot).1 k
      refine (add_le_add_right (Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left
          (witnessEndpoint_absoluteMass_le_pivotMass (F k) (pivot k) (-R r) κ ℓ s
            hκ hℓ hs (hSummable k)) bot_le) _).trans ?_
      have he (k : Fin (2*d)) :
          ENNReal.ofReal (c₁ ^ (k.val + 1)) * ENNReal.ofReal (s ^ 2 * B k) =
            ENNReal.ofReal ((s ^ 2 * c₁ ^ (k.val + 1)) * B k) := by
        rw [← ENNReal.ofReal_mul (pow_nonneg hc₁ _)]
        congr 1
        ring
      simp only [hF]
      change ENNReal.ofReal ‖coeff ∅‖ + ∑ k, ENNReal.ofReal (c₁ ^ (k.val + 1)) *
        ENNReal.ofReal (s ^ 2 * B k) ≤ _
      simp only [he]
      have hBn (k : Fin (2*d)) : 0 ≤ (s ^ 2 * c₁ ^ (k.val + 1)) * B k :=
        mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg hc₁ _)) (hB k)
      rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => hBn k),
        ← ENNReal.ofReal_add (norm_nonneg _) (Finset.sum_nonneg fun k _ => hBn k)]
      exact ENNReal.ofReal_le_ofReal (hM pivot)
    refine ⟨habs row fun _ _ => rfl, ?_⟩
    let planar (k : Fin (2*d)) (v : X k) :=
      (witnessEndpointAbsoluteLiftPhase p θ v)⁻¹ * row k v
    have hnorm (k : Fin (2*d)) (v : X k) : ‖planar k v‖ = ‖row k v‖ := by
      dsimp only [planar]
      rw [norm_mul, norm_inv, witnessEndpointAbsoluteLiftPhase_norm p θ hθ, inv_one, one_mul]
    refine ⟨planar, hnorm, ?_, ?_⟩
    · intro k z
      apply (hrows k z).1.congr_fun
      intro v
      have hne : witnessEndpointAbsoluteLiftPhase p θ v.val ≠ 0 :=
        norm_ne_zero_iff.mp (by rw [witnessEndpointAbsoluteLiftPhase_norm p θ hθ]; exact one_ne_zero)
      dsimp only [planar]
      rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    · intro P raw radius hradius hcap
      let A (k : Fin (2*d)) := jetKernelOneStepAlternating (P k)
      have hm := habs planar hnorm
      apply witnessEndpoint_exteriorRowsRaw_weightedMass_le A κ s radius c₁
        (singleInsertionNorm out a c₀ x Q) hradius hcap
      simp only [witnessEndpoint_exteriorRowsRaw_degreeMass]
      exact le_trans le_add_self hm

end TiltedIsing.Impl.Transfer
