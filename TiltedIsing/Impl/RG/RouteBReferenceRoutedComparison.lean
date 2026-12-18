-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneRoutedLattice
public import TiltedIsing.Impl.Reference.C3QuarticSampledShell
import TiltedIsing.Impl.RG.RouteBReferenceRoutedCharge
import TiltedIsing.Impl.RG.CoefficientRgReferenceWickChartScaling
import Mathlib.Tactic

/-! # A mixed-order C.3 matching on the lattice momentum route -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51 GMT20Parameters

/-- Each field slot receives the signed lattice momentum of its
occurrence. Each source slot receives the sum of the labelled momenta
assigned to that slot. -/
theorem routeB_planeLegMomentum_eq_slots
    {r q t m : ℕ} {f src : Fin (r + 1) → ℕ}
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ v, Fin (f v))
    (slot : Fin m → Σ v, Fin (src v)) (σ : Equiv.Perm (Fin q)) (w : Fin q → Fin 2)
    (α : Fin t → Fin 4) (u : Fin t → ℝ × ℝ) (η : Fin m → ℝ × ℝ)
    (mm : Fin q → ReferenceSamplingPlane) (v : Fin (r + 1)) :
    let κ : Fin t ⊕ Fin m → ReferenceSamplingPlane :=
      Sum.elim (fun l => referenceWickCenterMomentum (jetLabelSign (α l) • u l))
        (fun l => referenceWickCenterMomentum (η l))
    let ind (x : Fin (f v)) := slotEnum q t (pick.symm ⟨v, x⟩)
    planeLegMomentum pick slot σ mm κ v =
      Sum.elim (fun x => referenceWickCenterMomentum
        (jetLabelSign (routedSlotLabels σ w α (ind x)) •
          routedSlotMomenta σ (referenceWickAngularMomentum ∘ mm) u (ind x)))
        (fun x => referenceWickCenterMomentum (∑ l, if slot l = ⟨v, x⟩ then η l else 0)) := by
  intro κ ind
  funext x
  rcases x with x | x
  · exact planeLegMomentum_inl_eq pick slot σ w α u mm
      (referenceWickAngularMomentum ∘ mm) (fun e => (referenceWickCenterMomentum_angular _).symm)
      κ (fun _ => rfl) v x
  · change (∑ l, if slot l = ⟨v, x⟩ then referenceWickCenterMomentum (η l) else 0) =
      referenceWickCenterMomentum (∑ l, if slot l = ⟨v, x⟩ then η l else 0)
    rw [referenceWickCenterMomentum_sum]
    apply Finset.sum_congr rfl
    intro l _
    by_cases hl : slot l = ⟨v, x⟩ <;> simp [hl, referenceWickCenterMomentum_zero]

/-- A connected matching with transported colours, including the case
with no retained fermions. With incoming leaf symbols identified on
the nonzero line support, the lattice-momentum integral evaluates to
the plane readout with its retained derivatives and its explicit
volume and covariance conversion factors. -/
theorem routeB_latticeRouted_mul_eq_of_leafSymbols
    {W : CoefficientRgCompactLiquidWeightSet} {s : {x : ℝ // 0 < x}} {support b : ℝ}
    (B : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b)
    {r q t m : ℕ} {f src : Fin (r + 1) → ℕ}
    (g : ℂ) (j : ℕ)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ v, Fin (f v)) (root : Fin (r + 1))
    (word : ∀ v, Fin (f v) ≃ Fin (A.words v).length)
    (hword : ∀ v x, (A.words v).get (word v x) = slotEnum q t (pick.symm ⟨v, x⟩))
    (hret : ∀ a, (pick (.inr (.inr a))).1 = A.owner (Fin.natAdd (q + q) a))
    (slot : Fin m → Σ v, Fin (src v)) (σ : Equiv.Perm (Fin q)) (w : Fin q → Fin 2)
    (α : Fin t → Fin 4) (u : Fin t → ℝ × ℝ) (η : Fin m → ℝ × ℝ)
    (χ ψ : Fin q → Bool) (dirs : ∀ v, Fin (f v) → List (Fin 2))
    (U : ∀ v, VectorMeasure ((Fin (f v) ⊕ Fin (src v)) → ℝ × ℝ) ℂ)
    (hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤)
    (hm : ∀ e, χ (σ e) = ψ e)
    (hchir : ∀ e, χ (σ e) =
      decide (packet7C3Chirality (referenceLatticeOrientedFlavor (packet7C3SelectedChart B i)
        (w e)) = 1))
    (hneutral : ∀ v, ∑ l, referenceFlavorCharge
      (routedSlotLabels σ w α ((A.words v).get l)) = 0)
    (F : ∀ v, (Fin (f v) → Fin 4) → (Fin (f v) → ℝ × ℝ) → (Fin (src v) → ℝ × ℝ) → ℂ) :
    let D := packet7C3SelectedChart B i
    let P := packet7C3Parameters D
    let h := planeHalf_pos D
    let G := diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc
    let a (v : Fin (r + 1)) := A.wickCenterCharges σ D.shell.p w α u v +
      referenceWickCenterMomentum (∑ l, if (slot l).1 = v then η l else 0)
    let κ : Fin t ⊕ Fin m → ReferenceSamplingPlane :=
      Sum.elim (fun l => referenceWickCenterMomentum (jetLabelSign (α l) • u l))
        (fun l => referenceWickCenterMomentum (η l))
    let ind (v : Fin (r + 1)) (x : Fin (f v)) := slotEnum q t (pick.symm ⟨v, x⟩)
    let β (v : Fin (r + 1)) := routedSlotLabels σ w α ∘ ind v
    let source (v : Fin (r + 1)) (x : Fin (src v)) :=
      ∑ l, if slot l = ⟨v, x⟩ then η l else 0
    let z := nativeStepRatio D g
    let lines (k : {e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane) :=
      referenceWickAngularMomentum ∘ G.routeMomenta a k
    (∀ l, momentumNorm (D.A (u l)) < 2 * infraredScale D.shell j) →
    ((∑ l, infraredPhysicalMomenta D.shell.p α u l) + ∑ l, η l = 0) →
    (∀ k v,
      (∀ x, momentumNorm (D.A (routedSlotMomenta σ (lines k) u (ind v x))) <
        2 * infraredScale D.shell j) →
      ((∑ x, infraredPhysicalMomenta D.shell.p (β v)
        (routedSlotMomenta σ (lines k) u ∘ ind v) x) +
        (∑ l, if (slot l).1 = v then η l else 0) = 0) →
      F v (β v) (routedSlotMomenta σ (lines k) u ∘ ind v) (source v) =
        planeLeafSymbolTerm P h (U v) (dirs v)
          (planeLegMomentum pick slot σ (G.routeMomenta a k) κ v)) →
    (∏ l : Fin t, planeDerivFactor P h (κ (.inl l))
        (dirs (pick (.inr (.inr l))).1 (pick (.inr (.inr l))).2)) *
        planeRoutedReadoutTerm D g j A pick root χ ψ dirs slot U κ σ =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        (((((packet7InitialRadius D / 2) ^ 2 : ℝ) : ℂ) ^
          Fintype.card {v : Fin (r + 1) // v ≠ root}) *
          (((P.sqrtDisc : ℂ) / ((packet7InitialRadius D / 2 : ℝ) : ℂ)) ^ q *
            ∫ k, (∏ e : Fin q, criticalComplexShells D z true j (w e) (lines k e)) *
              ∏ v, F v (β v) (routedSlotMomenta σ (lines k) u ∘ ind v) (source v)
              ∂(Measure.pi fun _ => (volume : Measure ReferenceSamplingPlane)))) := by
  intro D P h G a κ ind β source z lines hu hzero hleaf
  rw [planeRoutedReadoutTerm_mul_retained_eq D g j A pick root χ ψ dirs slot U κ σ hc hm]
  have hcharge : retainedCharge (retainedVertex pick slot) κ = a := by
    funext v
    rw [show a v = A.wickCenterCharges σ D.shell.p w α u v +
        referenceWickCenterMomentum (∑ l, if (slot l).1 = v then η l else 0) from rfl,
      wickCenterCharges_eq_retainedCharge A σ D.shell.p w α u v (hneutral v)]
    unfold retainedCharge
    simp only [Fintype.sum_sum_type, retainedVertex, κ, Sum.elim_inl, Sum.elim_inr,
      planeRetainedMomenta, hret, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    rw [referenceWickCenterMomentum_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    by_cases hv : (slot l).1 = v <;> simp [hv, referenceWickCenterMomentum_zero]
  rw [hcharge]
  congr 1
  congr 1
  congr 1
  apply integral_congr_ae
  filter_upwards with k
  have hline (e : Fin q) :
      P.shellMultiplier (packet7InitialRadius D) j (nativeStepRatio D g j)
        (if χ (σ e) then 1 else -1) (P.chartInv (lines k e)) =
      criticalComplexShells D z true j (w e) (lines k e) := by
    rw [hchir, chirality_of_orientedFlavor]
    exact packet7C3Selected_shellMultiplier_eq_sampled B i j z (w e) (lines k e)
  change (∏ e : Fin q, P.shellMultiplier (packet7InitialRadius D) j (nativeStepRatio D g j)
      (if χ (σ e) then 1 else -1) (P.chartInv (lines k e))) * _ = _
  simp only [hline]
  by_cases hk : ∀ e, criticalComplexShells D z true j (w e) (lines k e) ≠ 0
  · congr 1
    refine Finset.prod_congr rfl fun v _ => (hleaf k v ?_ ?_).symm
    · intro x
      have hslot (l : Fin (q + q + t)) :
          momentumNorm (D.A (routedSlotMomenta σ (lines k) u l)) <
            2 * infraredScale D.shell j := by
        refine Fin.addCases (fun l => ?_) (fun l => ?_) l
        · refine Fin.addCases (fun e => ?_) (fun e => ?_) l
          · simpa only [routedSlotMomenta, Fin.append_left, Function.comp_apply] using
              criticalComplexReferenceShell_adaptedNorm_lt D z j (w (σ.symm e)) _ (hk (σ.symm e))
          · simpa only [routedSlotMomenta, Fin.append_left, Fin.append_right] using
              criticalComplexReferenceShell_adaptedNorm_lt D z j (w e) _ (hk e)
        · simpa only [routedSlotMomenta, Fin.append_right] using hu l
      exact hslot (ind v x)
    · have hv := A.routeB_source_word_conserves root σ hc D.shell.p w α u
        (fun l => (slot l).1) η hzero k v
      change (∑ x, infraredPhysicalMomenta D.shell.p
        (routedSlotLabels σ w α ∘ (A.words v).get)
        (routedSlotMomenta σ (lines k) u ∘ (A.words v).get) x) +
        (∑ l, if (slot l).1 = v then η l else 0) = 0 at hv
      rw [← (word v).sum_comp] at hv
      simpa only [infraredPhysicalMomenta, Function.comp_apply, hword, β, ind] using hv
  · push Not at hk
    obtain ⟨e, he⟩ := hk
    rw [Finset.prod_eq_zero (Finset.mem_univ e) he, zero_mul, zero_mul]

end TiltedIsing.Impl.Reference.Packet7R1
