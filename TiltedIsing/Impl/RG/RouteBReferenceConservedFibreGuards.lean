-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceConservedPlaneFibre
public import TiltedIsing.Impl.RG.RouteBReferenceConservedWordMask
import TiltedIsing.Impl.RG.RouteBReferenceLatticeDegreeFibre

/-! # Neutral word restrictions in the conserved datum fibres -/

public section

open Classical
open scoped BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- On a complete ordered word, the lattice guard filters by the same child
neutrality as the plane guard and by the datum's Boolean colour word. -/
theorem routeB_conservedDatum_wordGuard_iff
    (D : AdaptedInfraredCutoffData) {r : ℕ} (a : JetKernelOneStepColorDatum r)
    (π : ∀ v, Equiv.Perm (Fin (a.degree v+2)))
    (legs : ∀ v, Fin (a.degree v+2) → SelectedPlaneLeg)
    (lab : ∀ v, Fin (a.family.words v).length → Fin 4) :
    (∀ v, (∀ l, (legs v (π v l)).1 =
        planeColourOfLabel D (lab v (Fin.cast (a.length v).symm l))) ∧
      a.mask v (fun l => (lab v l, JetMultiIndex.zero)) ∧
      (∑ l, referenceFlavorCharge (lab v l)) = 0) ↔
    (∀ v l, a.color v l = !(legs v (π v l)).1.2) ∧
      (∀ v, PlaneFlavourNeutral D (Prod.fst ∘ legs v)) ∧
      (∀ v l, (legs v (π v l)).1 =
        planeColourOfLabel D (lab v (Fin.cast (a.length v).symm l))) := by
  constructor
  · intro h
    have hMask v := (routeB_orderedWordMask_neutral_iff D a v (π v)
      (Prod.fst ∘ legs v) (lab v) (fun l => ((h v).1 l).symm)).mp (h v).2
    exact ⟨fun v => (hMask v).1, fun v => (hMask v).2, fun v => (h v).1⟩
  · rintro ⟨hColor, hNeutral, hLabel⟩ v
    exact ⟨hLabel v, (routeB_orderedWordMask_neutral_iff D a v (π v)
      (Prod.fst ∘ legs v) (lab v) (fun l => (hLabel v l).symm)).mpr
      ⟨hColor v, hNeutral v⟩⟩

/-- The entire ordered shape read vanishes when one of its incoming coefficient
measures vanishes. This holds before the exterior alternation is taken. -/
theorem routeB_retainedExteriorRead_eq_zero_of_zeroChild
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {f m : ℕ}
    {out : Fin f → SelectedPlaneLeg} (s : SelectedPlaneShape (m := m) out)
    (B : SelectedPlaneWords) (col : Fin m → Fin 3)
    (μ : Fin f ⊕ Fin m → ReferenceSamplingPlane)
    (v : Fin (s.r+1)) (h : selectedPlaneVertexInput s B col v = 0) :
    routeB_retainedExteriorRead D g j s B col μ = 0 := by
  unfold routeB_retainedExteriorRead
  simp only [fun σ => routeB_planeMatching_eq_zero_of_zeroChild D g j s B col μ σ v h,
    Finset.sum_const_zero, mul_zero]

/-- Only neutral child words survive in the signed ordered read of a fixed
plane arity-degree fibre. The coefficient measure hypothesis is imposed at
the ordered source slots of each child. -/
theorem routeB_conservedPlaneFibre_sum_eq_neutral
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j f m r : ℕ) (d : Fin (r+1) → ℕ)
    (B : SelectedPlaneWords) (col : Fin m → Fin 3) (γ : Fin f → Bool × Bool)
    (μ : Fin f ⊕ Fin m → ReferenceSamplingPlane)
    (hB : ∀ n k (legs : Fin n → SelectedPlaneLeg) (c : Fin k → Fin 3),
      2 ≤ n → Even n → k ≤ m →
      ¬ PlaneFlavourNeutral D (Prod.fst ∘ legs) → B n k legs c = 0) :
    let Shape := {s : Σ out : Fin f → SelectedPlaneLeg, SelectedPlaneShape (m := m) out //
      (s.2.r = 0 → 0 < s.2.q) ∧
      (⟨s.2.r, s.2.fields⟩ : Σ n : ℕ, Fin (n+1) → ℕ) = ⟨r, fun v => d v+2⟩}
    let Neutral (s : Shape) := ∀ v, PlaneFlavourNeutral D (Prod.fst ∘ s.val.2.legs v)
    let read (s : Shape) :=
      ∑ ξ : Equiv.Perm (Fin f), (ξ.sign : ℂ) *
        if (Prod.fst ∘ s.val.1) = γ ∘ ξ then
          routeB_retainedExteriorRead D g j s.val.2 B col
            (μ ∘ Equiv.sumCongr ξ (Equiv.refl (Fin m)))
        else 0
    (∑' s : Shape, read s) = ∑' s : {s : Shape // Neutral s}, read s.val := by
  intro Shape Neutral read
  trans ∑' s, Set.indicator {s | Neutral s} read s
  swap
  · exact (tsum_subtype {s | Neutral s} read).symm
  apply tsum_congr
  intro s
  by_cases hn : Neutral s
  · exact (Set.indicator_of_mem (show s ∈ {s | Neutral s} from hn) _).symm
  · rw [Set.indicator_of_notMem (show s ∉ {s | Neutral s} from hn)]
    have hex : ∃ v, ¬ PlaneFlavourNeutral D (Prod.fst ∘ s.val.2.legs v) :=
      not_forall.mp hn
    obtain ⟨v,hv⟩ := hex
    unfold read
    apply Finset.sum_eq_zero
    intro ξ _
    have hEven := s.val.2.fields_even v
    have hPos := s.val.2.fields_positive v
    have hMin : 2 ≤ s.val.2.fields v := by
      obtain ⟨k, hk⟩ := hEven
      omega
    have hSource : s.val.2.sources v ≤ m := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective
        (fun l : Fin (s.val.2.sources v) => s.val.2.sourceSlots.symm ⟨v,l⟩)
        (fun _ _ h => Fin.ext (congrArg (fun a => a.2.val)
          (s.val.2.sourceSlots.symm.injective h)))
    have hZ : selectedPlaneVertexInput s.val.2 B col v = 0 :=
      hB _ _ _ _ hMin hEven hSource hv
    rw [routeB_retainedExteriorRead_eq_zero_of_zeroChild D g j s.val.2 B col
      (μ ∘ Equiv.sumCongr ξ (Equiv.refl (Fin m))) v hZ]
    simp

/-- The matching sum in the allocated datum formula may discard all failed
child masks and charged child labels. Connectivity stays in the original
dependent conditional so no routed integral is formed for a disconnected graph. -/
theorem routeB_allocatedPreparedLoop_sum_eq_guarded
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ) (B : SelectedPlaneWords)
    {r m : ℕ} (d : JetKernelOneStepColorDatum (r+1)) (owner : Fin m → Fin (r+1))
    (α : Fin d.external → Fin 4) (u : Fin d.external → ℝ × ℝ)
    (η : Fin m → ℝ × ℝ) (col : Fin m → Fin 3) :
    let valid (σ : Equiv.Perm (Fin d.pairs)) (ω : Fin d.pairs → Fin 2) :=
      ∀ v, let lab := routedSlotLabels σ ω α ∘ (d.family.words v).get
           d.mask v (fun l => (lab l, JetMultiIndex.zero)) ∧
             (∑ l, referenceFlavorCharge (lab l)) = 0
    (∑ σ, if hc : (diracWickContractionGraph d.family.blackVertex
        d.family.whiteVertex σ).reachableSetoid = ⊤ then
      ∑ ω, routeBAllocatedPreparedLoop D z j B d owner σ ω hc α u η col
      else 0) =
    ∑ σ, if hc : (diracWickContractionGraph d.family.blackVertex
        d.family.whiteVertex σ).reachableSetoid = ⊤ then
      ∑ ω, if valid σ ω then routeBAllocatedPreparedLoop D z j B d owner σ ω hc α u η col
        else 0
      else 0 := by
  intro valid
  refine Finset.sum_congr rfl fun σ _ => ?_
  split
  · rename_i hc
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hv : valid σ ω
    · rw [ite_eq_left hv]
    · rw [ite_eq_right hv]
      obtain ⟨v, hv⟩ := not_forall.mp hv
      exact routeB_allocatedPreparedLoop_eq_zero_of_rejectedChild D z j B d owner
        σ ω hc α u η col v hv
  · rfl

/-- At fixed arity and degrees, transpose the complete words and local
permutations with the lattice datum and its exterior permutations. The
resulting datum sum is over the colour fibre of that fixed neutral word. -/
theorem routeB_conservedDatum_sum_transpose_words
    (D : AdaptedInfraredCutoffData) {r f : ℕ} (d : Fin (r+1) → ℕ) :
    let Datum := {a : JetKernelOneStepColorDatum (r+1) //
      a.degree = d ∧ a.external = f ∧ (r = 0 → 0 < a.pairs)}
    let Word := ∀ v, (Fin (d v+2) → SelectedPlaneLeg)
    let Perm := ∀ v, Equiv.Perm (Fin (d v+2))
    let neutral (w : Word) := ∀ v, PlaneFlavourNeutral D (Prod.fst ∘ w v)
    let color (w : Word) (π : Perm) (a : Datum) := ∀ v l,
      a.val.color v (Fin.cast (congrArg (· + 2) (congrFun a.property.1 v).symm) l) =
        !(w v (π v l)).1.2
    ∀ (row : (a : Datum) → Equiv.Perm (Fin a.val.external) → Perm → Word → ℂ),
      (∑' a : Datum, ∑ e, ∑ i : ∀ v, Equiv.Perm (Fin (d v+2)) × (Fin (d v+2) → SelectedPlaneLeg),
        if neutral (fun v => (i v).2) ∧ color (fun v => (i v).2) (fun v => (i v).1.symm) a
        then row a e (fun v => (i v).1.symm) (fun v => (i v).2) else 0) =
      ∑' w : {w : Word // neutral w}, ∑ π : Perm,
        ∑' a : {a : Datum // color w.val π a}, ∑ e, row a.val e π w.val := by
  intro Datum Word Perm neutral color row
  letI : Finite {a : JetKernelOneStepColorDatum (r+1) // a.degree = d} :=
    routeB_latticeDatum_finite_degreeFibre d
  haveI : Finite Datum := Finite.of_injective
    (fun a => (⟨a.val, a.property.1⟩ : {a : JetKernelOneStepColorDatum (r+1) // a.degree = d}))
    (fun _ _ h => Subtype.ext (congrArg (fun x : {a : JetKernelOneStepColorDatum (r+1) //
      a.degree = d} => x.val) h))
  letI := Fintype.ofFinite Datum
  let E : (∀ v, Equiv.Perm (Fin (d v+2)) × (Fin (d v+2) → SelectedPlaneLeg)) ≃ Word × Perm :=
    { toFun := fun i => (fun v => (i v).2, fun v => (i v).1.symm)
      invFun := fun x v => ((x.2 v).symm, x.1 v)
      left_inv := fun i => funext fun v => Prod.ext (Equiv.symm_symm _) rfl
      right_inv := fun x => Prod.ext rfl (funext fun v => Equiv.symm_symm _) }
  let term (w : Word) (π : Perm) (a : Datum) :=
    if neutral w ∧ color w π a then ∑ e, row a e π w else 0
  trans ∑ w : Word, ∑ π : Perm, ∑ a : Datum, term w π a
  · have hE (a : Datum) (e : Equiv.Perm (Fin a.val.external)) :
        (∑ i : ∀ v, Equiv.Perm (Fin (d v+2)) × (Fin (d v+2) → SelectedPlaneLeg),
          if neutral (fun v => (i v).2) ∧ color (fun v => (i v).2) (fun v => (i v).1.symm) a
          then row a e (fun v => (i v).1.symm) (fun v => (i v).2) else 0) =
        ∑ w : Word, ∑ π : Perm, if neutral w ∧ color w π a then row a e π w else 0 := by
      trans ∑ x : Word × Perm, if neutral x.1 ∧ color x.1 x.2 a then row a e x.2 x.1 else 0
      · exact Fintype.sum_equiv E _ _ (fun _ => rfl)
      · exact Fintype.sum_prod_type _
    rw [tsum_fintype]
    simp_rw [hE]
    trans ∑ a : Datum, ∑ w : Word, ∑ π : Perm, term w π a
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun π _ => ?_
      by_cases h : neutral w ∧ color w π a <;> simp [term, h]
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun w _ => Finset.sum_comm
  · trans ∑' w : Word, Set.indicator {w | neutral w}
        (fun w => ∑ π : Perm, ∑' a : {a : Datum // color w π a}, ∑ e, row a.val e π w) w
    swap
    · exact (tsum_subtype _ _).symm
    rw [tsum_fintype]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : neutral w
    · rw [Set.indicator_of_mem (show w ∈ {w | neutral w} from hw)]
      refine Finset.sum_congr rfl fun π _ => ?_
      trans ∑' a : Datum, Set.indicator {a | color w π a}
        (fun a => ∑ e, row a e π w) a
      swap
      · exact (tsum_subtype _ _).symm
      rw [tsum_fintype]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : color w π a
      · rw [Set.indicator_of_mem (show a ∈ {a | color w π a} from h)]
        simp [term, hw, h]
      · rw [Set.indicator_of_notMem (show a ∉ {a | color w π a} from h)]
        simp [term, h]
    · rw [Set.indicator_of_notMem (show w ∉ {w | neutral w} from hw)]
      simp [term, hw]

private theorem tsum_sigma_finite_rows {X : Type*} {Y : X → Type*}
    [Fintype X] [∀ x, Fintype (Y x)] (F : (Σ x, Y x) → ℂ) :
    (∑ x, ∑ y, F ⟨x,y⟩) = ∑' z, F z := by
  rw [tsum_fintype]
  exact (Fintype.sum_sigma F).symm

/-- The restricted datum sum after transposition uses the very same
datum and exterior permutation as the fixed-word comparison. -/
theorem routeB_conservedDatum_wordFibre_tsum
    {r f : ℕ} (d : Fin (r+1) → ℕ)
    (w : ∀ v, Fin (d v+2) → SelectedPlaneLeg)
    (π : ∀ v, Equiv.Perm (Fin (d v+2)))
    (row : (a : JetKernelOneStepColorDatum (r+1)) → Equiv.Perm (Fin a.external) → ℂ) :
    let Datum := {a : JetKernelOneStepColorDatum (r+1) //
      a.degree = d ∧ a.external = f ∧ (r = 0 → 0 < a.pairs)}
    let color (a : JetKernelOneStepColorDatum (r+1)) (h : a.degree = d) := ∀ v l,
      a.color v (Fin.cast (congrArg (· + 2) (congrFun h v).symm) l) = !(w v (π v l)).1.2
    let Fixed := {x : Σ a : {a : JetKernelOneStepColorDatum (r+1) // ∃ h, color a h},
      Equiv.Perm (Fin a.val.external) // x.1.val.external = f ∧ (r = 0 → 0 < x.1.val.pairs)}
    (∑' a : {a : Datum // color a.val a.property.1}, ∑ e, row a.val.val e) =
      ∑' x : Fixed, row x.val.1.val x.val.2 := by
  intro Datum color Fixed
  let Match := {a : Datum // color a.val a.property.1}
  let E : (Σ a : Match, Equiv.Perm (Fin a.val.val.external)) ≃ Fixed :=
    { toFun := fun x =>
        ⟨⟨⟨x.1.val.val, x.1.val.property.1, x.1.property⟩, x.2⟩, x.1.val.property.2⟩
      invFun := fun x =>
        ⟨⟨⟨x.val.1.val, x.val.1.property.choose, x.property⟩,
          x.val.1.property.choose_spec⟩, x.val.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  haveI : Finite Datum := by
    letI : Finite {a : JetKernelOneStepColorDatum (r+1) // a.degree = d} :=
      routeB_latticeDatum_finite_degreeFibre d
    exact Finite.of_injective
      (fun a : Datum => (⟨a.val, a.property.1⟩ : {a : JetKernelOneStepColorDatum (r+1) // a.degree = d}))
      (fun _ _ h => Subtype.ext (congrArg (fun x : {a : JetKernelOneStepColorDatum (r+1) //
        a.degree = d} => x.val) h))
  letI := Fintype.ofFinite Match
  rw [tsum_fintype]
  trans ∑' x : Σ a : Match, Equiv.Perm (Fin a.val.val.external), row x.1.val.val x.2
  · exact tsum_sigma_finite_rows
      (fun x : Σ a : Match, Equiv.Perm (Fin a.val.val.external) => row x.1.val.val x.2)
  · exact E.tsum_eq (fun x : Fixed => row x.val.1.val x.val.2)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
