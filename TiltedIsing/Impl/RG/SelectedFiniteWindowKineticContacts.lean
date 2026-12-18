-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAmplitudeSuccessor
public import TiltedIsing.Impl.Reference.PositionKineticAtoms
public import TiltedIsing.Impl.Reference.PositionContactVariation
import all TiltedIsing.Impl.Reference.PositionKineticAtoms
public import TiltedIsing.Impl.Reference.PositionHistoryTorusLimit
import Mathlib.Tactic

/-! # Kinetic contacts at the actual finite-window ratio -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- The finite-window kinetic subtraction in receiving units, evaluated
at its own outgoing ratio. Each atom retains its derivative slot. -/
@[expose] noncomputable def finiteWindowKineticContacts
    (z : ℂ) : ∀ m, NativePositionLocalLabel m → ℂ := by
  classical
  let kinetic : NativePositionLocalLabel 0 → ℂ := fun l =>
    match l with
    | .inl (β, some (field, axis)) =>
      if field = 1 ∧ β = nativePositionLocalPairColors (β 0).1 then
        (1 + z)⁻¹ * z * (if axis = 0 then 1 else Complex.I * (if (β 0).1 then 1 else -1))
      else 0
    | _ => 0
  exact Fin.cases (motive := fun m => NativePositionLocalLabel m → ℂ) kinetic (fun _ _ => 0)

private theorem finiteWindowKineticContacts_sum (z : ℂ)
    (F : NativePositionLocalLabel 0 → ℂ) :
    ∑ l, F l * finiteWindowKineticContacts z 0 l =
      ∑ χ : Bool, ∑ axis : Fin 2, F (nativePositionKineticLabel χ axis) *
        finiteWindowKineticContacts z 0 (nativePositionKineticLabel χ axis) := by
  classical
  let S : Finset (NativePositionLocalLabel 0) :=
    Finset.univ.image fun p : Bool × Fin 2 => nativePositionKineticLabel p.1 p.2
  rw [← Finset.sum_subset (Finset.subset_univ S), Finset.sum_image
    (fun p _ q _ h => kineticLabel_injective h), Fintype.sum_prod_type]
  intro l _ hl
  suffices h : finiteWindowKineticContacts z 0 l = 0 by rw [h, mul_zero]
  rcases l with ⟨β, _ | ⟨field, axis⟩⟩ | β
  · rfl
  · change (if field = 1 ∧ β = nativePositionLocalPairColors (β 0).1 then _ else 0) = 0
    rw [ite_eq_right_iff]
    rintro ⟨rfl, hβ⟩
    exact absurd (Finset.mem_image.mpr ⟨((β 0).1, axis), Finset.mem_univ _, by
      simp only [nativePositionKineticLabel, ← hβ]; rfl⟩) hl
  · rfl

/-- On a translation-neutral coordinate the four finite-window kinetic
atoms give the actual local quadratic subtraction, with its outgoing
field divisor. -/
theorem finiteWindowKineticContacts_coord_eq (w : Window) (g : ℝ) (j : ℕ)
    (u : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L)))
    (hNeutral : ∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation (packet7InitialRadius w.D) w.L
      (packet7InitialRadius w.D / 2 * w.L) z l) = 1) :
    let L := w.L
    let c := packet7InitialRadius w.D
    let P := packet7C3Parameters w.D
    let T := c/2*L
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
    let a : ℂ := (Real.sqrt ((c/2)^3 * P.sqrtDisc) : ℂ)⁻¹
    let read := (basis (irDim c L)).coord u
    let z := zAt w g (j+1)
    let K := localQuadratic c L (fun _ => 0) (fun w =>
      (z * Complex.I * P.sqrtDisc, -z * ((w : ℤ) : ℂ) * P.sqrtDisc))
    (∑ l : NativePositionLocalLabel 0, (T : ℂ)^2 * nativeOrdinaryLabelledRetainedRead c L T a read
        (nativePositionLocalWordLabels.colors 0 l)
        (fun k => (nativePositionLocalWordLabels.directions 0 l k).map ![(1,0),(0,1)]) 0 *
        finiteWindowKineticContacts z 0 l) =
      (1 + z)⁻¹ ^ (u.card/2) * read K := by
  classical
  intro L c P T a read z K
  have hL : 0 < L := w.pos
  let : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  have hT : 0 < T := Fact.out
  have hc : 0 < c := by
    have : 0 < c/2 := pos_of_mul_pos_left hT hL.le
    linarith
  let ζ := 1 + z
  let C (i : IRPair c L) := read (phi false (irEquiv c L i) * phi true (irEquiv c L i))
  let e : Fin 2 → ℝ × ℝ := ![((1 : ℝ), (0 : ℝ)), (0, 1)]
  have hSum := finiteWindowKineticContacts_sum z (fun l => (T : ℂ)^2 *
    nativeOrdinaryLabelledRetainedRead c L T a read (nativePositionLocalWordLabels.colors 0 l)
      (fun k => (nativePositionLocalWordLabels.directions 0 l k).map ![(1,0),(0,1)]) 0)
  rw [hSum]
  have hR (χ : Bool) (axis : Fin 2) :
      nativeOrdinaryLabelledRetainedRead c L T a read
        (nativePositionLocalWordLabels.colors 0 (nativePositionKineticLabel χ axis))
        (fun k => (nativePositionLocalWordLabels.directions 0
          (nativePositionKineticLabel χ axis) k).map ![(1,0),(0,1)]) 0 =
      ∑ i : IRPair c L, (if decide (i.2 = 1) = χ then
        -(a⁻¹^2 * (((T : ℂ)^2)⁻¹)^2) * referenceDensityTorusRawFourierPhase T i.1.val (-(e axis))
        else 0) * C i :=
    nativePositionKineticPairRead_eq c L T hT a u hNeutral χ axis
  have hKin (χ : Bool) (axis : Fin 2) :
      finiteWindowKineticContacts z 0 (nativePositionKineticLabel χ axis) =
        ζ⁻¹ * z * (if axis = 0 then 1 else Complex.I * (if χ then 1 else -1)) := by
    change (if (1 : Fin 2) = 1 ∧ nativePositionLocalPairColors χ =
      nativePositionLocalPairColors (nativePositionLocalPairColors χ 0).1 then _ else 0) = _
    exact ite_eq_left ⟨rfl, rfl⟩
  have hQuad : read K = ((L : ℂ)^2)⁻¹ * ∑ i : IRPair c L,
      -((0 + ((adaptedMode L i.1.1).1 : ℂ) * (z * Complex.I * P.sqrtDisc) +
        ((adaptedMode L i.1.1).2 : ℂ) * (-z * ((i.2 : ℤ) : ℂ) * P.sqrtDisc)) * C i) := by
    simp only [K, localQuadratic, map_smul, smul_eq_mul, map_sum]
    congr 1
    rw [← Finset.sum_coe_sort (irModes c L), ← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [C, phiMode, dite_eq_left i.1.2, phi, gen_anticomm (phiIdx _ true), map_neg]
    ring
  have ha : a⁻¹ ^ 2 = (((c/2)^3 * P.sqrtDisc : ℝ) : ℂ) := by
    simp only [a, inv_inv, ← Complex.ofReal_pow]
    rw [Real.sq_sqrt (mul_nonneg (pow_nonneg (by linarith) _) P.sqrtDisc_pos.le)]
  simp only [hR, hKin, hQuad, Fintype.sum_bool, Fin.sum_univ_two, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hC := coord_phiPair_rescale (irDim c L) u ζ⁻¹ (irEquiv c L i)
  change ζ⁻¹ ^ (u.card/2) * C i = ζ⁻¹ * C i at hC
  obtain ⟨⟨n, hn⟩, w⟩ := i
  simp only [ζ] at hC
  generalize C (⟨n, hn⟩, w) = Ci at hC ⊢
  rw [show ∀ A B : ℂ, (1 + z)⁻¹ ^ (u.card/2) * (A * -(B * Ci)) =
    -(A*B) * ((1 + z)⁻¹ ^ (u.card/2) * Ci) from fun A B => by ring, hC]
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hL' : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  rcases Int.units_eq_one_or w with rfl | rfl <;>
  simp only [decide_true, (by decide : decide ((-1 : ℤˣ) = 1) = false), ite_true, ite_false, Bool.true_eq_false,
    Bool.false_eq_true, referenceDensityTorusRawFourierPhase, referenceDensityShellMomentum,
    referenceDensityPhysicalModeMomentum, referenceDensityModeCoordinate, adaptedMode, e,
    Matrix.cons_val_zero, Matrix.cons_val_one, Prod.smul_fst, Prod.smul_snd, Prod.fst_neg,
    Prod.snd_neg, smul_eq_mul, Fin.isValue, zero_mul, mul_zero, zero_add, add_zero,
    ite_eq_right (show (1 : Fin 2) ≠ 0 by decide), Units.val_one, Units.val_neg, Int.cast_one,
    Int.cast_neg, ha, T] <;>
  push_cast <;>
  field_simp <;>
  (try simp only [ζ]) <;>
  ring_nf <;>
  (try simp only [Complex.I_sq]) <;>
  ring

/-- Restoring the finite contact block and subtracting its kinetic atom costs
only the finite sum of the outgoing engineering weights. -/
theorem finiteWindowPreparedContacts_mass_le_of_amplitudes
    (m : Fin 2) (T κ ρ R : ℝ) [Fact (0 < R*T)] (z : ℂ)
    (a : ∀ n, NativePositionLocalLabel n → ℂ) (M : ℝ≥0∞)
    (hM : ∀ l, ‖a m l‖ₑ ≤ M) :
    let labels := nativePositionLocalWordLabels
    nativeJetFamilyMass (labels.degree m) T κ ρ R R (labels.directions m)
      (nativePositionContactAtoms labels a m -
        nativePositionContactAtoms labels (finiteWindowKineticContacts z) m) ≤
      ENNReal.ofReal (∑ l : NativePositionLocalLabel m,
        nativeJetContactWeight m.val ρ R (labels.directions m l)) * (M + ‖(1 + z)⁻¹ * z‖ₑ) := by
  classical
  intro labels
  let Z := ‖(1 + z)⁻¹ * z‖ₑ
  have hKin (n : Fin 2) (l : NativePositionLocalLabel n) : ‖finiteWindowKineticContacts z n l‖ₑ ≤ Z := by
    refine Fin.cases (motive := fun n => ∀ l, ‖finiteWindowKineticContacts z n l‖ₑ ≤ Z) ?_ ?_ n l
    · rintro (⟨β, _ | ⟨field, axis⟩⟩ | β)
      · simp [finiteWindowKineticContacts]
      · change ‖if field = 1 ∧ β = nativePositionLocalPairColors (β 0).1 then
          (1 + z)⁻¹ * z * (if axis = 0 then 1 else Complex.I * (if (β 0).1 then 1 else -1))
          else 0‖ₑ ≤ Z
        by_cases hLabel : field = 1 ∧ β = nativePositionLocalPairColors (β 0).1
        · rw [if_pos hLabel, enorm_mul]
          have hPhase : ‖if axis = 0 then (1 : ℂ) else Complex.I * (if (β 0).1 then 1 else -1)‖ = 1 := by
            split_ifs <;> simp
          have hPhaseE := congrArg ENNReal.ofReal hPhase
          rw [ofReal_norm, ENNReal.ofReal_one] at hPhaseE
          rw [hPhaseE, mul_one]
        · rw [if_neg hLabel, enorm_zero]
          exact zero_le
      · simp [finiteWindowKineticContacts]
    · intro n l
      simp [finiteWindowKineticContacts]
  apply nativePositionContactAtoms_torus_differenceMass_le
  intro l
  exact enorm_sub_le.trans (add_le_add (hM l) (hKin m l))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
