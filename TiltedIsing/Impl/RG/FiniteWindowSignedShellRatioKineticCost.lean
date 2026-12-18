-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedBaseRemainder
import all TiltedIsing.Impl.Reference.PositionKineticAtoms
import TiltedIsing.Impl.Reference.LabelledContacts
import TiltedIsing.Impl.Reference.PositionUndividedKinetic
import TiltedIsing.Impl.Reference.C3SeedPreparedKinetic
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferMarkedTrim
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferWordConservation
import Mathlib.Tactic

/-! # The unit kinetic counterterm in the ordinary shell norm -/

public section

open MeasureTheory TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann
open GMT20Parameters TwoBlock Packet7R1
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

private theorem unitKinetic_coord_eq_fourAtoms
    (w : Window) (u : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) :
    let c := packet7InitialRadius w.D
    let L := w.L
    let P := packet7C3Parameters w.D
    let T := c / 2 * L
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
    let a := stagedFieldUnit w
    let K := localQuadratic c L (fun _ => 0) (fun f =>
      ((1 : ℂ) * Complex.I * P.sqrtDisc, -(1 : ℂ) * ((f : ℤ) : ℂ) * P.sqrtDisc))
    let read := (basis _).coord u
    (∀ x, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T x l) = 1) →
    (∑ χ : Bool, ∑ axis : Fin 2, (T : ℂ)^2 *
      (nativeOrdinaryLabelledRetainedRead c L T a read
        (nativePositionLocalPairColors χ)
        (fun k => (nativePositionQuadraticContactDirs (some (1, axis)) k).map ![(1,0),(0,1)]) 0 *
        (if axis = 0 then (1 : ℂ) else Complex.I * (if χ then 1 else -1)))) = read K := by
  classical
  intro c L P T a K read hNeutral
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  have hc : 0 < c := by
    have := packet7InitialRadius_half_pos w.D
    dsimp only [c]
    linarith
  let C (i : IRPair c L) := read (phi false (irEquiv c L i) * phi true (irEquiv c L i))
  let e : Fin 2 → ℝ × ℝ := ![(1, 0), (0, 1)]
  have hRead (χ : Bool) (axis : Fin 2) :
      nativeOrdinaryLabelledRetainedRead c L T a read (nativePositionLocalPairColors χ)
        (fun k => (nativePositionQuadraticContactDirs (some (1, axis)) k).map ![(1,0),(0,1)]) 0 =
      ∑ i : IRPair c L, (if decide (i.2 = 1) = χ then
        -(a⁻¹^2 * (((T : ℂ)^2)⁻¹)^2) * referenceDensityTorusRawFourierPhase T i.1.val (-(e axis))
        else 0) * C i :=
    nativePositionKineticPairRead_eq c L T Fact.out a u hNeutral χ axis
  have hQuad : read K = ((L : ℂ)^2)⁻¹ * ∑ i : IRPair c L,
      -((0 + ((adaptedMode L i.1.1).1 : ℂ) * ((1 : ℂ) * Complex.I * P.sqrtDisc) +
        ((adaptedMode L i.1.1).2 : ℂ) * (-(1 : ℂ) * ((i.2 : ℤ) : ℂ) * P.sqrtDisc)) * C i) := by
    simp only [K, localQuadratic, map_smul, smul_eq_mul, map_sum]
    congr 1
    rw [← Finset.sum_coe_sort (irModes c L), ← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [C, phiMode, dite_eq_left i.1.2, phi, gen_anticomm (phiIdx _ true), map_neg]
    ring
  have ha : a⁻¹ ^ 2 = (((c/2)^3 * P.sqrtDisc : ℝ) : ℂ) := by
    simp only [a, stagedFieldUnit, inv_inv, ← Complex.ofReal_pow]
    exact congrArg Complex.ofReal (Real.sq_sqrt (mul_nonneg
      (pow_nonneg (half_pos hc).le _) P.sqrtDisc_pos.le))
  simp only [hRead, hQuad, Fintype.sum_bool, Fin.sum_univ_two, Finset.mul_sum,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨⟨n, hn⟩, f⟩ := i
  generalize C (⟨n, hn⟩, f) = Ci
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hL' : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr w.pos.ne'
  rcases Int.units_eq_one_or f with rfl | rfl <;>
    simp only [decide_true, (by decide : decide ((-1 : ℤˣ) = 1) = false), ite_true,
      ite_false, Bool.true_eq_false, referenceDensityTorusRawFourierPhase,
      referenceDensityShellMomentum, referenceDensityPhysicalModeMomentum, referenceDensityModeCoordinate,
      adaptedMode, e, Matrix.cons_val_zero, Matrix.cons_val_one, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_neg, Prod.snd_neg, smul_eq_mul, Fin.isValue, zero_mul, mul_zero, zero_add,
      add_zero, ite_eq_right (show (1 : Fin 2) ≠ 0 by decide), Units.val_one, Units.val_neg,
      Int.cast_one, Int.cast_neg, ha, T] <;>
    push_cast <;> field_simp <;> ring_nf <;> (try simp only [Complex.I_sq]) <;> ring

/-- The unit kinetic correction has four restored Dirac atoms with one
derivative each. Its ordinary cost is uniform in the period and the shell. -/
theorem stagedOrdinaryNuExt_unitKinetic_le (w : Window) (H κ : ℝ) (j : ℕ) :
    let c := packet7InitialRadius w.D
    let P := packet7C3Parameters w.D
    let K := localQuadratic c w.L (fun _ => 0) (fun f =>
      ((1 : ℂ) * Complex.I * P.sqrtDisc, -(1 : ℂ) * ((f : ℤ) : ℂ) * P.sqrtDisc))
    stagedOrdinaryNuExt w H κ j (fun u => (basis _).coord u K) ≤ ENNReal.ofReal (4 * H^2) := by
  classical
  intro c P K
  let T := c / 2 * w.L
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  let I := Bool × Fin 2
  let a (i : I) : ℂ := if i.2 = 0 then 1 else Complex.I * (if i.1 then 1 else -1)
  let dirs (i : I) := nativePositionQuadraticContactDirs (some (1, i.2))
  let μ (i : I) : VM 2 0 := VectorMeasure.dirac 0 (a i)
  have hμ (i : I) : IsFiniteMeasure (μ i).variation := by
    change IsFiniteMeasure (VectorMeasure.dirac 0 (a i) : VM 2 0).variation
    rw [VectorMeasure.variation_dirac]
    exact ⟨by simp⟩
  let atom (i : I) : StagedTerm w :=
    { f := 2
      two_le := le_rfl
      even_f := by decide
      β := nativePositionLocalPairColors i.1
      dirs := dirs i
      kernel := μ i
      coeff := 1
      dirs_len := by intro k; simp only [dirs, nativePositionQuadraticContactDirs]; split <;> simp
      finite_variation := hμ i }
  let l := (Finset.univ : Finset I).toList
  have hsum (u : Finset (Fin (4 * irDim c w.L))) :
      ∑ i, (atom i).ordinaryValue u = (basis _).coord u K := by
    by_cases hu : ∀ x, (∏ f ∈ u, nativeCenteredRetainedTranslation c w.L T x f) = 1
    · have hAtom (i : I) : (atom i).ordinaryValue u =
          (T : ℂ)^2 * (nativeOrdinaryLabelledRetainedRead c w.L T (stagedFieldUnit w)
            ((basis _).coord u) (nativePositionLocalPairColors i.1)
            (fun k => (dirs i k).map ![(1,0),(0,1)]) 0 * a i) := by
        simpa only [atom, StagedTerm.ordinaryValue, one_mul, μ, stagedFieldUnit] using
          TwoRun.finiteWindowTransferWord_coord_dirac_zero w (nativePositionLocalPairColors i.1)
            (dirs i) (m := 0) Fin.elim0 (a i) u
            (fun x => by simpa only [Fin.prod_univ_zero] using hu x)
      simp only [hAtom]
      change (∑ i : Bool × Fin 2, _) = _
      rw [Fintype.sum_prod_type]
      exact unitKinetic_coord_eq_fourAtoms w u hu
    · have hzero (i : I) : (atom i).ordinaryValue u = 0 := by
        letI : IsFiniteMeasure (μ i).variation := hμ i
        simpa only [atom, StagedTerm.ordinaryValue, one_mul] using
          TwoRun.finiteWindowTransferWord_coord_eq_zero_of_nonconserving w (by decide : Even 2)
            (nativePositionLocalPairColors i.1) (dirs i) (m := 0) Fin.elim0 (μ i) u
            (by simpa only [Fin.prod_univ_zero] using not_forall.mp hu)
      have hNoPair (i : IRPair c w.L) : {phiIdx (irEquiv c w.L i) false,
          phiIdx (irEquiv c w.L i) true} ≠ u := by
        intro h
        apply hu
        intro x
        rw [← h, Finset.pair_comm]
        exact nativeCenteredRetainedTranslation_phiPair_neutral c w.L T (irEquiv c w.L i) x
      simp only [hzero, Finset.sum_const_zero, K, packet7C3Kinetic_coord_eq_sum]
      simp [hNoPair]
  have hl : stagedOrdinaryListValue (l.map atom) = fun u => (basis _).coord u K := by
    funext u
    rw [stagedOrdinaryListValue, List.map_map, Finset.sum_map_toList, Finset.sum_apply]
    exact hsum u
  refine (stagedOrdinaryNuExt_le w H κ j (l.map atom) hl).trans ?_
  have hMass (i : I) :
      ‖(atom i).coeff‖ₑ * stagedOrdinaryMass w H κ j (atom i).dirs (atom i).kernel =
        ENNReal.ofReal (H^2) := by
    let R := stagedScale j
    letI : Fact (0 < R * T) := ⟨mul_pos (stagedScale_pos j) Fact.out⟩
    have hOrder : ordinaryJetOrder (dirs i) = 1 := by
      simp [dirs, ordinaryJetOrder, Fin.sum_univ_two, nativePositionQuadraticContactDirs]
    have ha : ‖a i‖ₑ = 1 := by
      rcases i with ⟨χ, axis⟩
      fin_cases axis <;> cases χ <;>
        simp [a, ← ofReal_norm, Complex.norm_I]
    have hMassEq : stagedOrdinaryMass w H κ j (dirs i) (μ i) =
        ordinaryJetMass T κ H R R (dirs i) (μ i) := by
      unfold stagedOrdinaryMass stagedAnchoredVariation ordinaryJetMass
      rw [mul_pow, ← ENNReal.ofReal_mul' (inv_nonneg.mpr (sq_nonneg (stagedScale j)))]
      rfl
    change ‖(1 : ℂ)‖ₑ * stagedOrdinaryMass w H κ j (dirs i) (μ i) = _
    rw [enorm_one, one_mul, hMassEq]
    dsimp only [μ]
    rw [← nativeJetMass_zeroSources, nativeJetMass_dirac_contact (by infer_instance), ha, mul_one]
    congr 1
    rw [hOrder, Nat.add_zero, pow_one, Real.sq_sqrt (stagedScale_pos j).le]
    change H^2 * R * R / R^2 = H^2
    have hR : R ≠ 0 := (stagedScale_pos j).ne'
    rw [mul_assoc, ← pow_two, mul_div_cancel_right₀ _ (pow_ne_zero _ hR)]
  rw [List.map_map, Finset.sum_map_toList]
  simp only [Function.comp_def, hMass, Finset.sum_const, Finset.card_univ]
  rw [show Fintype.card I = 4 by simp [I]]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (4 : ℝ))]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
