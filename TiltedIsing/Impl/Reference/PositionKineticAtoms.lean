-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionShellSectorReadout
import Mathlib.Tactic

/-! # The kinetic atoms of the torus shell are the kinetic subtraction

On a translation-neutral exterior coordinate, the four ordered kinetic
atoms of the native position-space shell (one derivative on the second
field, along either axis, for either chirality) read out to the local
kinetic counterterm `localQuadratic` of the native shell input, divided
once by the outgoing field divisor. Off-diagonal mode pairs of an atom
are not neutral and do not contribute. -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem kineticTranslation_phiIdx (c L T : ℝ)
    (z : ℝ × ℝ) (i : Fin (irDim c L)) (p : Bool) :
    nativeCenteredRetainedTranslation c L T z (phiIdx i p) =
      Complex.exp (referenceDensityTorusRawFourierPhase T ((irEquiv c L).symm i).1.val
        (if p then -z else z)) := by
  have hd : (phiIdx i p).val / 2 = i.val := by
    cases p <;> simp only [phiIdx, Bool.false_eq_true, ite_false, ite_true] <;> omega
  have hm : ((phiIdx i p).val % 2 = 0) ↔ p = false := by
    cases p <;> simp [phiIdx]
  unfold nativeCenteredRetainedTranslation
  have hp : (phiIdx i p).val / 2 < irDim c L := hd.trans_lt i.isLt
  have hi : (⟨(phiIdx i p).val / 2, hp⟩ : Fin (irDim c L)) = i := Fin.ext hd
  rw [dite_eq_left hp, hi]
  cases p <;> simp [hm]

private theorem shellMomentum_injective {T : ℝ} (hT : 0 < T) {n n' : ℤ × ℤ}
    (h : referenceDensityShellMomentum T n = referenceDensityShellMomentum T n') : n = n' := by
  have h' : referenceDensityModeCoordinate n = referenceDensityModeCoordinate n' := by
    rw [referenceDensityModeCoordinate_eq_of_physicalMomentum T hT.ne',
      referenceDensityModeCoordinate_eq_of_physicalMomentum T hT.ne']
    simpa only [referenceDensityShellMomentum] using congrArg _ h
  simp only [referenceDensityModeCoordinate, Prod.mk.injEq, add_left_inj, Int.cast_inj] at h'
  exact Prod.ext h'.1 h'.2

/-- A pair of external fields at different modes is never a
translation-neutral coordinate. -/
theorem coord_phi_mul_phi_eq_zero_of_neutral (c L T : ℝ) (hT : 0 < T)
    (u : Finset (Fin (4*irDim c L)))
    (hNeutral : ∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) = 1)
    (i i' : Fin (irDim c L))
    (h : ((irEquiv c L).symm i).1 ≠ ((irEquiv c L).symm i').1) :
    (basis _).coord u (phi false i * phi true i') = 0 := by
  classical
  by_contra hne
  set t₁ := phiIdx i false
  set t₂ := phiIdx i' true
  have ht : t₁ ≠ t₂ := by simp [t₁, t₂, phiIdx_inj]
  have hu : u = {t₁, t₂} := by
    rcases lt_or_gt_of_ne ht with hlt | hgt
    · rw [phi, phi, ← basis_pair hlt, coord_basis] at hne
      split_ifs at hne with hS
      · exact hS.symm
      · exact absurd rfl hne
    · rw [phi, phi, gen_anticomm, ← basis_pair hgt, map_neg, coord_basis] at hne
      split_ifs at hne with hS
      · rw [← hS, Finset.pair_comm]
      · simp at hne
  let n := ((irEquiv c L).symm i).1.val
  let n' := ((irEquiv c L).symm i').1.val
  have hn : n ≠ n' := fun e => h (Subtype.ext e)
  let k := referenceDensityShellMomentum T n
  let k' := referenceDensityShellMomentum T n'
  let d : ℝ × ℝ := k - k'
  have hd : d ≠ 0 := fun e => hn (shellMomentum_injective hT (sub_eq_zero.mp e))
  have hpos : 0 < d.1^2 + d.2^2 := by
    rcases d with ⟨d₁, d₂⟩
    by_contra hle
    have h₁ : d₁ = 0 := by nlinarith [sq_nonneg d₁, sq_nonneg d₂]
    have h₂ : d₂ = 0 := by nlinarith [sq_nonneg d₁, sq_nonneg d₂]
    exact hd (by simp [h₁, h₂])
  let z : ℝ × ℝ := (Real.pi / (d.1^2 + d.2^2)) • d
  have hz := hNeutral z
  rw [hu, Finset.prod_insert (by simpa using ht), Finset.prod_singleton,
    kineticTranslation_phiIdx, kineticTranslation_phiIdx, ← Complex.exp_add] at hz
  have hexp : referenceDensityTorusRawFourierPhase T n (if false = true then -z else z) +
      referenceDensityTorusRawFourierPhase T n' (if true = true then -z else z) =
      -(Real.pi : ℂ) * Complex.I := by
    simp only [Bool.false_eq_true, ite_false, ite_true, referenceDensityTorusRawFourierPhase,
      Prod.fst_neg, Prod.snd_neg]
    have hk : (k.1 * z.1 + k.2 * z.2) + (k'.1 * -z.1 + k'.2 * -z.2) = Real.pi := by
      simp only [z, d, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
      have hne' : (k.1 - k'.1)^2 + (k.2 - k'.2)^2 ≠ 0 := hpos.ne'
      field_simp
      ring
    change -Complex.I * ((k.1 * z.1 + k.2 * z.2 : ℝ) : ℂ) +
      -Complex.I * ((k'.1 * -z.1 + k'.2 * -z.2 : ℝ) : ℂ) = _
    rw [← mul_add, ← Complex.ofReal_add, hk]
    ring
  rw [hexp] at hz
  have : Complex.exp (-(Real.pi : ℂ) * Complex.I) = -1 := by
    rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  rw [this] at hz
  norm_num at hz

private theorem units_eq_of_decide_eq {w w' : ℤˣ} (h : decide (w = 1) = decide (w' = 1)) :
    w = w' := by
  rcases Int.units_eq_one_or w with rfl | rfl <;>
    rcases Int.units_eq_one_or w' with rfl | rfl <;> simp_all

private theorem iota_sum_single {m : ℕ} {J : Type*} [Fintype J] (x : J → ℂ)
    (idx : J → Fin (4*m)) :
    ExteriorAlgebra.ι ℂ (∑ j, x j • (Pi.single (idx j) 1 : Gen m)) =
      ∑ j, x j • gen (idx j) := by
  simp only [map_sum, map_smul, gen]

/-- **The kinetic pair atom.** On a translation-neutral coordinate the
ordered pair word of one chirality with one derivative on its second
field, at the coincident position, is diagonal in the modes. -/
theorem nativePositionKineticPairRead_eq (c L T : ℝ) (hT : 0 < T) (a : ℂ)
    (u : Finset (Fin (4*irDim c L)))
    (hNeutral : ∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) = 1)
    (χ : Bool) (axis : Fin 2) :
    nativeOrdinaryLabelledRetainedRead c L T a ((basis _).coord u)
      (nativePositionLocalPairColors χ)
      (fun i => (nativePositionQuadraticContactDirs (some (1, axis)) i).map
        ![((1 : ℝ), (0 : ℝ)), (0, 1)]) 0 =
    ∑ j : IRPair c L, (if decide (j.2 = 1) = χ then
        -(a⁻¹^2 * (((T : ℂ)^2)⁻¹)^2) * referenceDensityTorusRawFourierPhase T j.1.val
          (-((![((1 : ℝ), (0 : ℝ)), (0, 1)] : Fin 2 → ℝ × ℝ) axis))
      else 0) * (basis _).coord u (phi false (irEquiv c L j) * phi true (irEquiv c L j)) := by
  classical
  let e : Fin 2 → ℝ × ℝ := ![((1 : ℝ), (0 : ℝ)), (0, 1)]
  let x₀ (j : IRPair c L) : ℂ := if decide (j.2 = 1) = χ then ((T : ℂ)^2)⁻¹ * -a⁻¹ else 0
  let x₁ (j : IRPair c L) : ℂ := if decide (j.2 = 1) = χ then
    ((T : ℂ)^2)⁻¹ * referenceDensityTorusRawFourierPhase T j.1.val (-(e axis)) * a⁻¹ else 0
  have hv₀ : nativeOrdinaryOccurrenceJet c L T a (χ, true) [] 0 =
      ∑ j, x₀ j • (Pi.single (phiIdx (irEquiv c L j) false) 1 : Gen (irDim c L)) := by
    unfold nativeOrdinaryOccurrenceJet
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [x₀]
    split_ifs <;> simp [referenceDensityTorusRawFourierPhase, smul_smul]
  have hv₁ : nativeOrdinaryOccurrenceJet c L T a (χ, false) [e axis] 0 =
      ∑ j, x₁ j • (Pi.single (phiIdx (irEquiv c L j) true) 1 : Gen (irDim c L)) := by
    unfold nativeOrdinaryOccurrenceJet
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [x₁]
    have hph (n : ℤ × ℤ) : referenceDensityTorusRawFourierPhase T n 0 = 0 := by
      simp [referenceDensityTorusRawFourierPhase]
    split_ifs <;> simp_all [smul_smul, mul_comm]
  have hRead : nativeOrdinaryLabelledRetainedRead c L T a ((basis _).coord u)
      (nativePositionLocalPairColors χ)
      (fun i => (nativePositionQuadraticContactDirs (some (1, axis)) i).map e) 0 =
      (basis _).coord u (ExteriorAlgebra.ι ℂ (nativeOrdinaryOccurrenceJet c L T a (χ, true) [] 0) *
        ExteriorAlgebra.ι ℂ (nativeOrdinaryOccurrenceJet c L T a (χ, false) [e axis] 0)) := by
    unfold nativeOrdinaryLabelledRetainedRead
    rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_succ_apply,
      ExteriorAlgebra.ιMulti_zero_apply, mul_one]
    rfl
  change nativeOrdinaryLabelledRetainedRead c L T a ((basis _).coord u)
      (nativePositionLocalPairColors χ)
      (fun i => (nativePositionQuadraticContactDirs (some (1, axis)) i).map e) 0 = _
  rw [hRead, hv₀, hv₁, iota_sum_single, iota_sum_single, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, map_sum, Finset.sum_eq_single j]
  · simp only [x₀, x₁, smul_mul_smul_comm, map_smul, smul_eq_mul, phi]
    split_ifs <;> ring
  · intro j' _ hj'
    by_cases h₀ : decide (j.2 = 1) = χ
    · by_cases h₁ : decide (j'.2 = 1) = χ
      · have hw : j.2 = j'.2 := units_eq_of_decide_eq (h₀.trans h₁.symm)
        have hn : ((irEquiv c L).symm (irEquiv c L j)).1 ≠
            ((irEquiv c L).symm (irEquiv c L j')).1 := by
          simp only [Equiv.symm_apply_apply]
          exact fun h => hj' (Prod.ext h hw).symm
        have hz := coord_phi_mul_phi_eq_zero_of_neutral c L T hT u hNeutral _ _ hn
        simp only [phi] at hz
        rw [smul_mul_smul_comm, map_smul, hz, smul_zero]
      · simp [x₁, h₁]
    · simp [x₀, h₀]
  · simp

private theorem coord_phiPair_rescale (m : ℕ) (u : Finset (Fin (4*m))) (ζ : ℂ) (i : Fin m) :
    ζ ^ (u.card/2) * (basis m).coord u (phi false i * phi true i) =
      ζ * (basis m).coord u (phi false i * phi true i) := by
  classical
  have hlt : phiIdx i false < phiIdx i true := by
    simp [phiIdx, Fin.lt_def]
  rw [phi, phi, ← basis_pair hlt, coord_basis]
  split_ifs with h
  · rw [← h, Finset.card_pair hlt.ne]; simp
  · simp

/-- The ordered kinetic labels: one derivative on the second field of a
same-chirality pair, along either axis. -/
@[expose] def nativePositionKineticLabel (χ : Bool) (axis : Fin 2) : NativePositionLocalLabel 0 :=
  Sum.inl (nativePositionLocalPairColors χ, some (1, axis))

private theorem kineticLabel_injective :
    Function.Injective fun p : Bool × Fin 2 => nativePositionKineticLabel p.1 p.2 := by
  rintro ⟨χ, x⟩ ⟨χ', x'⟩ h
  have h' : (nativePositionLocalPairColors χ, some ((1 : Fin 2), x)) =
      (nativePositionLocalPairColors χ', some ((1 : Fin 2), x')) := Sum.inl_injective h
  simp only [Prod.mk.injEq, Option.some.injEq] at h'
  have hχ := congrFun h'.1 0
  simp only [nativePositionLocalPairColors, Matrix.cons_val_zero, Prod.mk.injEq] at hχ
  exact Prod.ext hχ.1 h'.2.2

/-- Only the kinetic labels carry a kinetic contact. -/
theorem nativePositionLocalLabel_sum_kinetic (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (F : NativePositionLocalLabel 0 → ℂ) :
    ∑ l, F l * nativePositionKineticContacts D g j 0 l =
      ∑ χ : Bool, ∑ axis : Fin 2, F (nativePositionKineticLabel χ axis) *
        nativePositionKineticContacts D g j 0 (nativePositionKineticLabel χ axis) := by
  classical
  let S : Finset (NativePositionLocalLabel 0) :=
    Finset.univ.image fun p : Bool × Fin 2 => nativePositionKineticLabel p.1 p.2
  rw [← Finset.sum_subset (Finset.subset_univ S), Finset.sum_image
    (fun p _ q _ h => kineticLabel_injective h), Fintype.sum_prod_type]
  intro l _ hl
  suffices h : nativePositionKineticContacts D g j 0 l = 0 by rw [h, mul_zero]
  rcases l with ⟨β, _ | ⟨field, axis⟩⟩ | β
  · rfl
  · change (if field = 1 ∧ β = nativePositionLocalPairColors (β 0).1 then _ else 0) = 0
    rw [ite_eq_right_iff]
    rintro ⟨rfl, hβ⟩
    exact absurd (Finset.mem_image.mpr ⟨((β 0).1, axis), Finset.mem_univ _, by
      simp only [nativePositionKineticLabel, ← hβ]; rfl⟩) hl
  · rfl

/-- **Kinetic atoms.** On a translation-neutral coordinate, the kinetic
atoms of the native shell rows read out to the local kinetic
counterterm of the next shell input, divided by the outgoing field
divisor. -/
theorem nativePositionKineticAtoms_coord_eq (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    {L : ℝ} (hL : 0 < L) [Fact (0 < packet7InitialRadius D / 2 * L)]
    (u : Finset (Fin (4 * irDim (packet7InitialRadius D) L)))
    (hNeutral : ∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation (packet7InitialRadius D) L
      (packet7InitialRadius D / 2 * L) z l) = 1) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let T := c/2*L
    let a : ℂ := (Real.sqrt ((c/2)^3 * P.sqrtDisc) : ℂ)⁻¹
    let read := (basis (irDim c L)).coord u
    let z := nativeStepRatio D g (j+1)
    let K := localQuadratic c L (fun _ => 0) (fun w =>
      (z * Complex.I * P.sqrtDisc, -z * ((w : ℤ) : ℂ) * P.sqrtDisc))
    (∑ l : NativePositionLocalLabel 0, (T : ℂ)^2 * nativeOrdinaryLabelledRetainedRead c L T a read
        (nativePositionLocalWordLabels.colors 0 l)
        (fun k => (nativePositionLocalWordLabels.directions 0 l k).map ![(1,0),(0,1)]) 0 *
        nativePositionKineticContacts D g (j+1) 0 l) =
      (nativeDivisor D g (j+1))⁻¹ ^ (u.card/2) * read K := by
  classical
  intro c P T a read z K
  have hT : 0 < T := Fact.out
  have hc : 0 < c := by
    have : 0 < c/2 := pos_of_mul_pos_left hT hL.le
    linarith
  let ζ := nativeDivisor D g (j+1)
  let C (i : IRPair c L) := read (phi false (irEquiv c L i) * phi true (irEquiv c L i))
  let e : Fin 2 → ℝ × ℝ := ![((1 : ℝ), (0 : ℝ)), (0, 1)]
  have hSum := nativePositionLocalLabel_sum_kinetic D g (j+1) (fun l => (T : ℂ)^2 *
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
      nativePositionKineticContacts D g (j+1) 0 (nativePositionKineticLabel χ axis) =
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
  rw [show ∀ A B : ℂ, (nativeDivisor D g (j+1))⁻¹ ^ (u.card/2) * (A * -(B * Ci)) =
    -(A*B) * ((nativeDivisor D g (j+1))⁻¹ ^ (u.card/2) * Ci) from fun A B => by ring, hC]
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

end TiltedIsing.Impl.Reference.Packet7R1
