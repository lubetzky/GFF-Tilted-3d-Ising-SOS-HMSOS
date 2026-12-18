-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceMarkedReceivingTrim
import TiltedIsing.Impl.Reference.W4B1LabelAtoms
import all TiltedIsing.Impl.Reference.PositionPlaneDiracTrim
import all TiltedIsing.Impl.Reference.PositionPlaneCarryContact
import all TiltedIsing.Impl.RG.CoefficientRgReferenceCanonicalTrimScaling
import all TiltedIsing.Impl.RG.ReferencePlanarWidthBilinearMassProjection
import Mathlib.Tactic

/-! # The plane symbol of a restored marked contact -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open Classical MeasureTheory TiltedIsing.Impl.RG GMT20Parameters

private theorem markedContact_planeTerm_two
    (D : AdaptedInfraredCutoffData) (pc : ∀ m, NativePositionLocalLabel m → ℂ)
    (l : NativePositionLocalLabel 1) (β : Fin 2 → Fin 4) (p : Fin 2 → ℝ × ℝ) :
    planeLabelTerm D (nativePositionLocalWordLabels.degree 1) (nativePositionLocalWordLabels.colors 1)
      (nativePositionLocalWordLabels.directions 1)
      (markedPush (nativePositionLocalWordLabels.degree 1)
        (nativePositionContactAtoms nativePositionLocalWordLabels pc 1)) 2 l β p =
      ∑ π : Equiv.Perm (Fin 2), (π.sign : ℂ) *
        (if (fun i => planeColourOfLabel D (β (π i))) = l then pc 1 l else 0) := by
  classical
  have hMap : (VectorMeasure.dirac 0 (pc 1 l)).map (fermionRestrict 2 1) =
      VectorMeasure.dirac 0 (pc 1 l) := by
    have hz : fermionRestrict 2 1 0 = 0 := by
      funext i
      rcases i with i | i
      · rfl
      · exact i.elim0
    rw [map_dirac' _ (measurable_fermionRestrict 2 1), hz]
  change planeLabelTerm D (fun _ : NativePositionLocalLabel 1 => 2) (fun l => l)
    (fun _ _ => []) (fun l => (VectorMeasure.dirac 0 (pc 1 l)).map (fermionRestrict 2 1))
      2 l β p = _
  simp only [planeLabelTerm, dite_true, Fin.cast_eq_self, planeColourLeaf, hMap]
  refine Finset.sum_congr rfl fun π _ => congrArg ((π.sign : ℂ) * ·) ?_
  by_cases h : (fun i => planeColourOfLabel D (β (π i))) = l
  · rw [if_pos h, if_pos (congrFun h), planeLatticeLeaf_nil_eq]
    simp [VectorMeasure.integral_dirac, o4WardSamplingPhase, momentumPairing]
  · rw [if_neg h, if_neg (fun he => h (funext he))]

/-- At two slots the complete contact readout is the amplitude on the
ordered colour word minus the amplitude on the exchanged word. Its
momentum is arbitrary because both fields lie at the origin. -/
theorem routeB_planeMarkedContact_sum_two
    (D : AdaptedInfraredCutoffData) (pc : ∀ m, NativePositionLocalLabel m → ℂ)
    (β : Fin 2 → Fin 4) (p : Fin 2 → ℝ × ℝ) :
    (∑ l : NativePositionLocalLabel 1,
      planeLabelTerm D (nativePositionLocalWordLabels.degree 1) (nativePositionLocalWordLabels.colors 1)
        (nativePositionLocalWordLabels.directions 1)
        (markedPush (nativePositionLocalWordLabels.degree 1)
          (nativePositionContactAtoms nativePositionLocalWordLabels pc 1)) 2 l β p) =
      pc 1 (fun i => planeColourOfLabel D (β i)) -
        pc 1 (fun i => planeColourOfLabel D (β (Equiv.swap 0 1 i))) := by
  classical
  simp only [markedContact_planeTerm_two]
  rw [Finset.sum_comm]
  have hsum (a : NativePositionLocalLabel 1) :
      (∑ l : NativePositionLocalLabel 1, if a = l then pc 1 l else 0) = pc 1 a := by
    rw [Finset.sum_eq_single a]
    · exact ite_eq_left rfl
    · intro l _ hl
      exact ite_eq_right (Ne.symm hl)
    · intro h
      exact (h (Finset.mem_univ a)).elim
  simp only [← Finset.mul_sum]
  rw [sum_perm_finTwo]
  norm_num [sub_eq_add_neg]
  exact congr (congrArg (fun a : ℂ => (a + ·)) (hsum (fun i => planeColourOfLabel D (β i))))
    (congrArg Neg.neg (hsum (fun i => planeColourOfLabel D (β (Equiv.swap 0 1 i)))))

private theorem markedContact_calibrated_diagonal
    (D : AdaptedInfraredCutoffData) (q : ℤˣ → ℂ)
    (pc : NativePositionLocalLabel 1 → ℂ)
    (hpc : ∀ l, (packet7C3SeedPhysicalFactor D 2 : ℂ) * pc l =
      (if l = nativePositionLocalPairColors true then q 1 else 0) +
      (if l = nativePositionLocalPairColors false then q (-1) else 0))
    (i : Fin 2) :
    let w := packet7C3Chirality (referenceLatticeOrientedFlavor D i)
    let α := jetQuadraticLabels i
    ((packet7C3SeedPhysicalFactor D 2 : ℂ) * pc (fun l => planeColourOfLabel D (α l)),
      (packet7C3SeedPhysicalFactor D 2 : ℂ) * pc (fun l => planeColourOfLabel D (α (Equiv.swap 0 1 l)))) =
        (0, q w) := by
  classical
  intro w α
  let c := decide (w = 1)
  have hOrd : (fun l => planeColourOfLabel D (α l)) = ![(c,false),(c,true)] := by
    funext l
    fin_cases l <;> simp [α, c, w, jetQuadraticLabels, planeColourOfLabel_black, planeColourOfLabel_white]
  have hSwap : (fun l => planeColourOfLabel D (α (Equiv.swap 0 1 l))) = nativePositionLocalPairColors c := by
    change (fun l => (fun k => planeColourOfLabel D (α k)) (Equiv.swap 0 1 l)) = _
    rw [hOrd]
    funext l
    fin_cases l <;> simp [nativePositionLocalPairColors]
  have hne (x : Bool) : (![ (c,false), (c,true)] : Fin 2 → Bool × Bool) ≠
      nativePositionLocalPairColors x := by
    intro he
    have hh := congrArg Prod.snd (congrFun he (0 : Fin 2))
    simp [nativePositionLocalPairColors] at hh
  have hχ : nativePositionLocalPairColors true ≠ nativePositionLocalPairColors false := by
    decide
  let ord : NativePositionLocalLabel 1 := ![(c,false),(c,true)]
  apply Prod.ext
  · change (packet7C3SeedPhysicalFactor D 2 : ℂ) * pc (fun l => planeColourOfLabel D (α l)) = 0
    calc
      _ = (packet7C3SeedPhysicalFactor D 2 : ℂ) * pc ord :=
        congrArg (fun l : NativePositionLocalLabel 1 => (packet7C3SeedPhysicalFactor D 2 : ℂ) * pc l) hOrd
      _ = 0 := by
        have hTrue : ord ≠ (nativePositionLocalPairColors true : NativePositionLocalLabel 1) := hne true
        have hFalse : ord ≠ (nativePositionLocalPairColors false : NativePositionLocalLabel 1) := hne false
        simpa only [ite_eq_right hTrue, ite_eq_right hFalse, add_zero] using hpc ord
  · change (packet7C3SeedPhysicalFactor D 2 : ℂ) *
      pc (fun l => planeColourOfLabel D (α (Equiv.swap 0 1 l))) = q w
    let rev : Bool → NativePositionLocalLabel 1 := nativePositionLocalPairColors
    have hRev (d : Bool) :
        (packet7C3SeedPhysicalFactor D 2 : ℂ) * pc (rev d) = if d then q 1 else q (-1) := by
      cases d
      · have he : rev false = (nativePositionLocalPairColors false : NativePositionLocalLabel 1) := rfl
        have hn : rev false ≠ (nativePositionLocalPairColors true : NativePositionLocalLabel 1) := Ne.symm hχ
        have h := hpc (rev false)
        rw [ite_eq_right hn, ite_eq_left he, zero_add] at h
        exact h
      · have he : rev true = (nativePositionLocalPairColors true : NativePositionLocalLabel 1) := rfl
        have hn : rev true ≠ (nativePositionLocalPairColors false : NativePositionLocalLabel 1) := hχ
        have h := hpc (rev true)
        rw [ite_eq_left he, ite_eq_right hn, add_zero] at h
        simpa only [ite_true] using h
    calc
      _ = (packet7C3SeedPhysicalFactor D 2 : ℂ) * pc (rev c) :=
        congrArg (fun l : NativePositionLocalLabel 1 => (packet7C3SeedPhysicalFactor D 2 : ℂ) * pc l) hSwap
      _ = _ := hRev c
      _ = q w := by
        rcases Int.units_eq_one_or w with h | h <;> simp [c, h]

/-- A restored native contact has exactly the removed quadratic
symbol on the conserving colour pairs, with the signed native order. -/
theorem routeB_planeMarkedContact_sum_two_of_nativeUnits
    (D : AdaptedInfraredCutoffData) (K : JetKernel D.shell.p) (q : ℤˣ → ℂ)
    (pc : ∀ m, NativePositionLocalLabel m → ℂ)
    (hpc : ∀ l, (packet7C3SeedPhysicalFactor D 2 : ℂ) * pc 1 l =
      (if l = nativePositionLocalPairColors true then q 1 else 0) +
      (if l = nativePositionLocalPairColors false then q (-1) else 0))
    (hQ : ∀ w, K.symbol 1 (fun l : Fin 2 => packet7C3SeedJetLabel D w (decide (l = 1))) 0 = q w)
    (β : Fin 2 → Fin 4) (hβ : ∑ l, referenceFlavorCharge (β l) = 0) (p : Fin 2 → ℝ × ℝ) :
    (packet7C3SeedPhysicalFactor D 2 : ℂ) *
      (∑ l : NativePositionLocalLabel 1,
        planeLabelTerm D (nativePositionLocalWordLabels.degree 1)
          (nativePositionLocalWordLabels.colors 1) (nativePositionLocalWordLabels.directions 1)
          (markedPush (nativePositionLocalWordLabels.degree 1)
            (nativePositionContactAtoms nativePositionLocalWordLabels pc 1)) 2 l β p) =
      K.symbol 1 β 0 := by
  classical
  obtain ⟨i, π, rfl⟩ := referenceQuadraticLabels_cases β hβ
  let w := packet7C3Chirality (referenceLatticeOrientedFlavor D i)
  let α := jetQuadraticLabels i
  have hI : referenceLatticeOrientedFlavor D (if w = 1 then 0 else 1) = i := by
    have hcase (t : Fin 2) : (if packet7C3Chirality t = 1 then 0 else 1) = t := by
      fin_cases t <;> decide
    rw [hcase (referenceLatticeOrientedFlavor D i), referenceLatticeOrientedFlavor_involutive]
  have hK : K.symbol 1 α 0 = -q w := by
    have h := routeB_nativeContact_pair_of_diagonal D K
      (fun t => K.symbol 1 (jetQuadraticLabels t) 0) (fun _ => rfl) w
    rw [hQ w, hI] at h
    exact neg_eq_iff_eq_neg.mp h.symm
  have hCharge : ∑ k, referenceFlavorCharge (α k) = 0 := by
    fin_cases i <;> decide
  have hz : jetWordMomentum D.shell.p (fun l => (α l, JetMultiIndex.zero)) + jetQuasiMomentum α 0 = 0 := by
    rw [referenceWordMomentum_eq_zero_of_flavorNeutral D.shell.p _ hCharge]
    simp [jetQuasiMomentum]
  have hZero : (0 : Fin 2 → ℝ × ℝ) ∘ π = 0 := rfl
  have hKPerm := K.symbol_permute 1 α 0 (hz.symm ▸ reference_zero_reciprocal) π
  rw [hZero, hK] at hKPerm
  have hTest := markedContact_calibrated_diagonal D q (pc 1) hpc i
  have hOrd : (packet7C3SeedPhysicalFactor D 2 : ℂ) *
      pc 1 (fun l => planeColourOfLabel D (α l)) = 0 := congrArg Prod.fst hTest
  have hSwap : (packet7C3SeedPhysicalFactor D 2 : ℂ) *
      pc 1 (fun l => planeColourOfLabel D (α (Equiv.swap 0 1 l))) = q w := congrArg Prod.snd hTest
  change _ = K.symbol 1 (α ∘ π) 0
  rw [routeB_planeMarkedContact_sum_two, mul_sub, hKPerm]
  rcases finTwo_perm_eq π with rfl | rfl
  · change (packet7C3SeedPhysicalFactor D 2 : ℂ) * pc 1 (fun l => planeColourOfLabel D (α l)) -
      (packet7C3SeedPhysicalFactor D 2 : ℂ) * pc 1 (fun l => planeColourOfLabel D (α (Equiv.swap 0 1 l))) = _
    rw [hOrd, hSwap]
    simp
  · have he : (fun l => planeColourOfLabel D (α (Equiv.swap 0 1 (Equiv.swap 0 1 l)))) =
        fun l => planeColourOfLabel D (α l) := by
      funext l
      rw [Equiv.swap_apply_self]
    change (packet7C3SeedPhysicalFactor D 2 : ℂ) *
        pc 1 (fun l => planeColourOfLabel D (α (Equiv.swap 0 1 l))) -
      (packet7C3SeedPhysicalFactor D 2 : ℂ) *
        pc 1 (fun l => planeColourOfLabel D (α (Equiv.swap 0 1 (Equiv.swap 0 1 l)))) = _
    rw [he, hOrd, hSwap]
    simp

end TiltedIsing.Impl.Reference.Packet7R1
