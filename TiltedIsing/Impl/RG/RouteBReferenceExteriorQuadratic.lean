-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedReceiverAction
import TiltedIsing.Impl.Reference.PositionHistoryContactLimit
import TiltedIsing.Impl.Reference.W4FirstShellSharpRead
import all TiltedIsing.Impl.Reference.PositionContactSlopeReadout
import all TiltedIsing.Impl.RG.RouteBReferenceReceiverExteriorAverage

/-! # Quadratic Taylor terms of the ordinary conserved receiver -/

public section

open MeasureTheory
open TiltedIsing.Impl.RG TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

local notation "QD" => nativePositionQuadraticContactDirs

private theorem quadraticContact_mass (U : VM 2 0) :
    nativePositionQuadraticContact nativePositionTrimGeometryP U = U Set.univ := by
  let : IsFiniteMeasure U.variation := complexMeasure_isFiniteMeasure_variation U
  rw [nativePositionQuadraticContact_plane_eq, vectorMeasure_integral_one]

private theorem receiverFirstMoment_contact
    (D : AdaptedInfraredCutoffData) (U : VM 2 0) (p : Slots 2 0 → Plane)
    (hU : Integrable (fun x : Pos 2 0 => ‖x (.inl 1) - x (.inl 0)‖) U.variation) :
    planeFirstMoment (packet7C3Parameters D) (packet7C3PositionScale_pos D) U p =
      ∑ axis : Fin 2, planeDerivFactor (packet7C3Parameters D) (packet7C3PositionScale_pos D)
        (p (.inl 1)) [axis] * nativePositionQuadraticSlopeContact nativePositionTrimGeometryP U axis := by
  let B := planeLinePairing (packet7C3Parameters D) (packet7C3PositionScale_pos D) (p (.inl 1))
  let component (axis : Fin 2) (x : Pos 2 0) : ℂ :=
    (nativePositionQuadraticComponent (x (.inl 1) - x (.inl 0)) axis : ℂ)
  have hmeas : Measurable (fun x : Pos 2 0 => x (.inl 1) - x (.inl 0)) :=
    (measurable_pi_apply _).sub (measurable_pi_apply _)
  have hi (axis : Fin 2) : U.Integrable (component axis) := by
    fin_cases axis
    · exact hU.mono' (Complex.measurable_ofReal.comp (measurable_fst.comp hmeas)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => by
          change ‖(((x (.inl 1) - x (.inl 0)).1 : ℝ) : ℂ)‖ ≤ _
          rw [Complex.norm_real]
          exact norm_fst_le _)
    · exact hU.mono' (Complex.measurable_ofReal.comp (measurable_snd.comp hmeas)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => by
          change ‖(((x (.inl 1) - x (.inl 0)).2 : ℝ) : ℂ)‖ ≤ _
          rw [Complex.norm_real]
          exact norm_snd_le _)
  have hp (y : ℝ × ℝ) : B y = B (planeUnit 0) * (y.1 : ℂ) + B (planeUnit 1) * (y.2 : ℂ) := by
    simp [B, planeLinePairing_eq, planeUnit, momentumPairing, Prod.smul_mk, smul_eq_mul]
    ring
  simp only [planeFirstMoment, Nat.one_lt_two, dite_true, Fin.sum_univ_two, planeDerivFactor,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  change (∫ᵛ x, B (x (.inl 1) - x (.inl 0)) ∂[ContinuousLinearMap.mul ℝ ℂ; U]) = _
  have htest : (fun x : Pos 2 0 => B (x (.inl 1) - x (.inl 0))) =
      fun x => B (planeUnit 0) * component 0 x + B (planeUnit 1) * component 1 x :=
    funext fun x => hp _
  rw [htest]
  rw [VectorMeasure.integral_fun_add ((hi 0).const_mul _) ((hi 1).const_mul _),
    referenceUV_pair_const_mul _ _ (hi 0), referenceUV_pair_const_mul _ _ (hi 1),
    nativePositionQuadraticSlopeContact_plane_eq U 0 (hi 0),
    nativePositionQuadraticSlopeContact_plane_eq U 1 (hi 1)]

/-- Each degree-two Taylor polynomial is the sum of the actual plane
contact amplitudes, evaluated on their original derivative slots. -/
theorem packet9RouteB_receiverLocal_quadraticContactAmplitudes
    (D : AdaptedInfraredCutoffData) {d : Fin 2 → List (Fin 2)}
    (tr : NativePositionTrim 2 0 d) (U : VM 2 0) (p : Slots 2 0 → Plane)
    (hU : Integrable (fun x : Pos 2 0 => ‖x (.inl 1) - x (.inl 0)‖) U.variation) :
    receiverLocal D d U p =
      ((tr.contactAmplitudes nativePositionTrimGeometryP U).map fun (ds, a) =>
        (∏ k : Fin 2, planeDerivFactor (packet7C3Parameters D) (packet7C3PositionScale_pos D)
          (p (.inl k)) (ds k)) * a).sum := by
  cases tr with
  | keep hk =>
    exact planeTrimLocal_of_keep (packet7C3Parameters D) (packet7C3PositionScale_pos D) d U p hk
  | quadratic _ _ hd =>
    rw [show receiverLocal D d U p = U Set.univ + planeFirstMoment
        (packet7C3Parameters D) (packet7C3PositionScale_pos D) U p by
          simp [receiverLocal, planeTrimLocal, hd],
      receiverFirstMoment_contact D U p hU, Fin.sum_univ_two]
    simp [NativePositionTrim.contactAmplitudes, quadraticContact_mass, Fin.prod_univ_two,
      nativePositionQuadraticContactDirs, planeDerivFactor]
  | slope _ _ hd =>
    simp [NativePositionTrim.contactAmplitudes, receiverLocal, planeTrimLocal, hd,
      quadraticContact_mass]
  | quartic hf _ _ => omega
  | marked _ hm _ => omega

private abbrev QuadLabel := (Fin 2 → Bool × Bool) × Option (Fin 2 × Fin 2)

private noncomputable def quadraticExteriorRead (D : AdaptedInfraredCutoffData)
    (α : Fin 2 → Bool × Bool) (p : Slots 2 0 → Plane) (q : QuadLabel) : ℂ :=
  ∑ π : Equiv.Perm (Fin 2), (π.sign : ℂ) *
    ((if q.1 = α ∘ π then (1 : ℂ) else 0) *
      ∏ k : Fin 2, planeDerivFactor (packet7C3Parameters D) (packet7C3PositionScale_pos D)
        (p (.inl (π k))) (nativePositionQuadraticContactDirs q.2 k))

private theorem quadraticExteriorRead_pair (D : AdaptedInfraredCutoffData)
    (α : Fin 2 → Bool × Bool) (p : Slots 2 0 → Plane) (q : QuadLabel) :
    quadraticExteriorRead D α p q =
      (if q.1 = α then (∏ k : Fin 2, planeDerivFactor
        (packet7C3Parameters D) (packet7C3PositionScale_pos D)
          (p (.inl k)) (nativePositionQuadraticContactDirs q.2 k)) else 0) -
      (if q.1 = α ∘ Equiv.swap 0 1 then (∏ k : Fin 2, planeDerivFactor
        (packet7C3Parameters D) (packet7C3PositionScale_pos D)
          (p (.inl (Equiv.swap 0 1 k))) (nativePositionQuadraticContactDirs q.2 k)) else 0) := by
  classical
  let sw : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hs (π : Equiv.Perm (Fin 2)) : π = 1 ∨ π = sw := by
    have hne : π 0 ≠ π 1 := π.injective.ne (by decide)
    generalize h₀ : π 0 = x at hne
    generalize h₁ : π 1 = y at hne
    fin_cases x <;> fin_cases y
    · exact (hne rfl).elim
    · left
      exact Equiv.ext (fun i => by fin_cases i <;> assumption)
    · right
      exact Equiv.ext (fun i => by fin_cases i <;> simpa [sw])
    · exact (hne rfl).elim
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, sw} := by
    ext π
    simpa [Finset.mem_insert, Finset.mem_singleton] using (hs π)
  have hne : (1 : Equiv.Perm (Fin 2)) ∉ ({sw} : Finset (Equiv.Perm (Fin 2))) := by
    simp only [Finset.mem_singleton]
    intro he
    have hh := Equiv.congr_fun he 0
    simp [sw] at hh
  unfold quadraticExteriorRead
  rw [hu, Finset.sum_insert hne, Finset.sum_singleton]
  simp only [sw, Equiv.Perm.sign_one, Equiv.Perm.sign_swap (show (0 : Fin 2) ≠ 1 by decide),
    Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_mul,
    neg_one_mul, Equiv.Perm.one_apply, sub_eq_add_neg, ite_mul, zero_mul]
  rfl

private theorem quadraticMomentum_sum (p : Slots 2 0 → Plane)
    (hp : ∑ k, p k = 0) : p (.inl 0) = -p (.inl 1) := by
  rw [Fintype.sum_sum_type, Fin.sum_univ_two, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hp
  exact eq_neg_of_add_eq_zero_left hp

private theorem quadraticExteriorRead_swap (D : AdaptedInfraredCutoffData)
    (α β : Fin 2 → Bool × Bool) (p : Slots 2 0 → Plane)
    (hp : ∑ k, p k = 0) (s : Option (Fin 2)) :
    quadraticExteriorRead D α p (β ∘ Equiv.swap 0 1, s.map fun a => (1,a)) =
      (if s.isSome then 1 else -1) * quadraticExteriorRead D α p (β, s.map fun a => (1,a)) := by
  classical
  let sw : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hcol : β ∘ sw = α ↔ β = α ∘ sw := by
    constructor <;> intro h <;> funext i <;> simpa [sw] using congrFun h (sw i)
  have hcol' : β ∘ sw = α ∘ sw ↔ β = α := by
    constructor
    · intro h
      funext i
      simpa [sw] using congrFun h (sw i)
    · rintro rfl
      rfl
  simp only [quadraticExteriorRead_pair]
  have hmom := quadraticMomentum_sum p hp
  rcases s with _ | a
  · simp [Option.map, Option.isSome, nativePositionQuadraticContactDirs, planeDerivFactor,
      show β ∘ Equiv.swap 0 1 = α ↔ β = α ∘ Equiv.swap 0 1 from hcol,
      show β ∘ Equiv.swap 0 1 = α ∘ Equiv.swap 0 1 ↔ β = α from hcol']
  · simp only [Option.map_some, Option.isSome_some, ite_true, one_mul, Fin.prod_univ_two]
    simp [nativePositionQuadraticContactDirs, planeDerivFactor, hmom,
      show β ∘ Equiv.swap 0 1 = α ↔ β = α ∘ Equiv.swap 0 1 from hcol,
      show β ∘ Equiv.swap 0 1 = α ∘ Equiv.swap 0 1 ↔ β = α from hcol']
    split_ifs <;> ring

private theorem quadraticExteriorRead_first (D : AdaptedInfraredCutoffData)
    (α β : Fin 2 → Bool × Bool) (p : Slots 2 0 → Plane)
    (hp : ∑ k, p k = 0) (a : Fin 2) :
    quadraticExteriorRead D α p (β, some (0,a)) =
      -quadraticExteriorRead D α p (β, some (1,a)) := by
  classical
  have hmom := quadraticMomentum_sum p hp
  simp [quadraticExteriorRead_pair, Fin.prod_univ_two, nativePositionQuadraticContactDirs,
    planeDerivFactor, hmom, Equiv.swap_apply_left, Equiv.swap_apply_right]
  split_ifs <;> ring

private theorem quadraticExteriorRead_signedSum_secondOrBare
    (D : AdaptedInfraredCutoffData) (α β : Fin 2 → Bool × Bool)
    (hβ : β 0 ≠ β 1) (p : Slots 2 0 → Plane) (hp : ∑ k, p k = 0) (a : Option (Fin 2)) :
    let s := a.map fun k => ((1 : Fin 2), k)
    quadraticExteriorRead D α p (β,s) =
      ∑ q : QuadLabel, nativePositionQuadraticContactSign β q.1
        (nativePositionQuadraticContactDirs s) (nativePositionQuadraticContactDirs q.2) *
          quadraticExteriorRead D α p q := by
  classical
  intro s
  let sw : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let idx := nativePositionLocalColorIndex
  let rev := β ∘ sw
  let γ := if idx (β 0) < idx (β 1) then β else rev
  have hrev0 : rev 0 = β 1 := by simp [rev, sw]
  have hrev1 : rev 1 = β 0 := by simp [rev, sw]
  have hne : idx (β 0) ≠ idx (β 1) := fun e => hβ (nativePositionLocalColorIndex_injective e)
  have hordered : idx (γ 0) < idx (γ 1) := by
    by_cases h : idx (β 0) < idx (β 1)
    · simp [γ,h]
    · simp only [γ,h,ite_false,hrev0,hrev1]
      omega
  have hunique (δ : Fin 2 → Bool × Bool) (hδ : idx (δ 0) ≤ idx (δ 1))
      (h : β = δ ∨ rev = δ) : δ = γ := by
    rcases h with rfl | rfl
    · have : idx (β 0) < idx (β 1) := lt_of_le_of_ne hδ hne
      simp [γ,this]
    · rw [hrev0,hrev1] at hδ
      simp [γ,not_lt_of_ge hδ]
  have hout (q : QuadLabel) (hq : q ≠ (γ,s)) :
      nativePositionQuadraticContactSign β q.1
        (nativePositionQuadraticContactDirs s) (nativePositionQuadraticContactDirs q.2) = 0 := by
    rcases q with ⟨δ,t⟩
    rcases a with _ | a
    · rcases t with _ | k
      · change nativePositionQuadraticContactSign β δ (fun _ => []) (fun _ => []) = 0
        rw [nativePositionQuadraticContactSign_bare]
        by_cases ht : idx (δ 0) < idx (δ 1)
        · have hn₁ : β ≠ δ := fun he => hq (by rw [hunique δ ht.le (.inl he)]; rfl)
          have hn₂ : rev ≠ δ := fun he => hq (by rw [hunique δ ht.le (.inr he)]; rfl)
          simpa [idx, rev, sw, Function.comp_def, ht, hn₁] using
            (show (if rev = δ then (-1 : ℂ) else 0) = 0 by simp [hn₂])
        · simp [idx,ht]
      · exact nativePositionQuadraticContactSign_nil_some β δ k
    · change nativePositionQuadraticContactSign β δ
        (nativePositionQuadraticContactDirs (some (1,a))) (nativePositionQuadraticContactDirs t) = 0
      rw [nativePositionQuadraticContactSign_second]
      split_ifs with ht hc
      · exact (hq (by rw [ht.1, hunique δ ht.2 hc]; rfl)).elim
      · rfl
      · rfl
  rw [Fintype.sum_eq_single (γ,s) (fun q hq => by rw [hout q hq,zero_mul])]
  have hswap := quadraticExteriorRead_swap D α β p hp a
  by_cases hsort : idx (β 0) < idx (β 1)
  · have hg : γ = β := by simp [γ,hsort]
    rw [hg]
    rcases a with _ | a
    · change _ = nativePositionQuadraticContactSign β β (fun _ => []) (fun _ => []) * _
      rw [nativePositionQuadraticContactSign_bare]
      simp [idx,hsort]
    · change _ = nativePositionQuadraticContactSign β β (nativePositionQuadraticContactDirs (some (1,a)))
          (nativePositionQuadraticContactDirs (some (1,a))) * _
      rw [nativePositionQuadraticContactSign_second]
      simp [idx, hsort.le]
  · have hg : γ = rev := by simp [γ,hsort]
    have hr := hg ▸ hordered
    have hn : β ≠ rev := fun he => hβ ((congrFun he 0).trans hrev0)
    rw [hg]
    rcases a with _ | a
    · change _ = nativePositionQuadraticContactSign β rev (fun _ => []) (fun _ => []) * _
      rw [nativePositionQuadraticContactSign_bare]
      have hr' : (fun i => β (Equiv.swap 0 1 i)) = rev := rfl
      rw [ite_eq_left hr, ite_eq_right hn, ite_eq_left hr']
      rw [show quadraticExteriorRead D α p (rev,s) = -quadraticExteriorRead D α p (β,s) by
        simpa [rev, sw, s] using hswap]
      ring
    · change _ = nativePositionQuadraticContactSign β rev (nativePositionQuadraticContactDirs (some (1,a)))
          (nativePositionQuadraticContactDirs (some (1,a))) * _
      rw [nativePositionQuadraticContactSign_second]
      have hr' : (fun i => β (Equiv.swap 0 1 i)) = rev := rfl
      rw [ite_eq_left ⟨rfl,hr.le⟩, ite_eq_left (Or.inr hr'),one_mul]
      simpa [rev, sw, s] using hswap.symm

private theorem quadraticExteriorRead_signedSum
    (D : AdaptedInfraredCutoffData) (α β : Fin 2 → Bool × Bool)
    (hβ : β 0 ≠ β 1) (p : Slots 2 0 → Plane) (hp : ∑ k, p k = 0)
    (s : Option (Fin 2 × Fin 2)) :
    quadraticExteriorRead D α p (β,s) =
      ∑ q : QuadLabel, nativePositionQuadraticContactSign β q.1
        (nativePositionQuadraticContactDirs s) (nativePositionQuadraticContactDirs q.2) *
          quadraticExteriorRead D α p q := by
  rcases s with _ | ⟨k,a⟩
  · exact quadraticExteriorRead_signedSum_secondOrBare D α β hβ p hp none
  · fin_cases k
    · have h := quadraticExteriorRead_signedSum_secondOrBare D α β hβ p hp (some a)
      simp only [Option.map_some] at h
      simp only [Fin.zero_eta]
      rw [quadraticExteriorRead_first D α β p hp, h]
      simp only [nativePositionQuadraticContactSign_first,
        neg_mul, Finset.sum_neg_distrib]
    · exact quadraticExteriorRead_signedSum_secondOrBare D α β hβ p hp (some a)

private theorem sum_contact_list {A J : Type*} [Fintype J]
    (l : List A) (F : J → A → ℂ) :
    (∑ j, (l.map (F j)).sum) = (l.map fun a => ∑ j, F j a).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

/-- The normalized Taylor polynomial of a quadratic row with distinct
colours is the sum of its ordered native contact contributions. -/
theorem packet9RouteB_exterior_quadraticContacts
    (D : AdaptedInfraredCutoffData) (ζ : ℂ) {d : Fin 2 → List (Fin 2)}
    (tr : NativePositionTrim 2 0 d) (U : VM 2 0) (β : ReceiverLegs 2)
    (hβ : (β 0).1 ≠ (β 1).1)
    (α : Fin 2 → Bool × Bool) (p : Slots 2 0 → Plane) (hp : ∑ k, p k = 0)
    (hU : Integrable (fun x : Pos 2 0 => ‖x (.inl 1) - x (.inl 0)‖) U.variation) :
    ζ⁻¹ * receiverAlt α p (fun γ q => if γ = β then receiverLocal D d U q else 0) =
      ∑ q : (Fin 2 → Bool × Bool) × Option (Fin 2 × Fin 2),
        nativePositionContactAmplitude (m := 0) tr nativePositionTrimGeometryP
          (Prod.fst ∘ β) ζ U (.inl q) *
        (∑ π : Equiv.Perm (Fin 2), (π.sign : ℂ) *
          ((if q.1 = α ∘ π then (1 : ℂ) else 0) *
            ∏ k : Fin 2, planeDerivFactor (packet7C3Parameters D) (packet7C3PositionScale_pos D)
              (p (.inl (π k))) (nativePositionQuadraticContactDirs q.2 k))) := by
  classical
  let L := tr.contactAmplitudes nativePositionTrimGeometryP U
  let colors := Prod.fst ∘ β
  let F (q : QuadLabel) (ds : Fin 2 → List (Fin 2)) :=
    nativePositionQuadraticContactSign colors q.1 ds (nativePositionQuadraticContactDirs q.2)
  let G (ds : Fin 2 → List (Fin 2)) (π : Equiv.Perm (Fin 2)) := (π.sign : ℂ) *
    ((if colors = α ∘ π then (1 : ℂ) else 0) *
      ∏ k : Fin 2, planeDerivFactor (packet7C3Parameters D) (packet7C3PositionScale_pos D)
        (p (.inl (π k))) (ds k))
  have hampl (q : QuadLabel) :
      nativePositionContactAmplitude (m := 0) tr nativePositionTrimGeometryP colors ζ U (.inl q) =
        ζ⁻¹ * (L.map fun a => F q a.1 * a.2).sum := by
    unfold nativePositionContactAmplitude
    simp only [show nativePositionLocalWordLabels.degree 0 (.inl q) = 2 from rfl,
      dite_true, Nat.reduceDiv, pow_one]
    rfl
  have hlocal (π : Equiv.Perm (Fin 2)) :
      (π.sign : ℂ) * ((if colors = α ∘ π then 1 else 0) *
        receiverLocal D d U (p ∘ Equiv.sumCongr π (Equiv.refl (Fin 0)))) =
      (L.map fun a => G a.1 π * a.2).sum := by
    rw [packet9RouteB_receiverLocal_quadraticContactAmplitudes D tr U _ hU]
    simp only [G, L, Function.comp_apply, Equiv.sumCongr_apply, Sum.map_inl, mul_assoc,
      List.sum_map_mul_left]
  change _ = ∑ q, nativePositionContactAmplitude (m := 0) tr nativePositionTrimGeometryP
    colors ζ U (.inl q) * quadraticExteriorRead D α p q
  rw [receiverAlt_singleWord]
  change ζ⁻¹ * (∑ π : Equiv.Perm (Fin 2), (π.sign : ℂ) * ((if colors = α ∘ π then 1 else 0) *
    receiverLocal D d U (p ∘ Equiv.sumCongr π (Equiv.refl (Fin 0))))) = _
  simp_rw [hlocal, hampl]
  simp only [mul_assoc]
  rw [← Finset.mul_sum]
  simp_rw [← List.sum_map_mul_right]
  rw [sum_contact_list, sum_contact_list]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  have hdirs : ∃ s, a.1 = nativePositionQuadraticContactDirs s := by
    cases tr with
    | keep _ => simp [L, NativePositionTrim.contactAmplitudes] at ha
    | quadratic _ _ _ =>
      simp only [L, NativePositionTrim.contactAmplitudes, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · exact ⟨none,rfl⟩
      · exact ⟨some (1,0),rfl⟩
      · exact ⟨some (1,1),rfl⟩
    | slope _ _ hd =>
      simp [L, NativePositionTrim.contactAmplitudes] at ha
      obtain ⟨s,hs⟩ := dirs_eq_of_order_one hd
      exact ⟨some s, (congrArg Prod.fst ha).trans hs⟩
    | quartic hf _ _ => omega
    | marked _ hm _ => omega
  obtain ⟨s,hs⟩ := hdirs
  simp only [hs, ← Finset.sum_mul]
  rw [show (∑ π, G (nativePositionQuadraticContactDirs s) π) =
    quadraticExteriorRead D α p (colors,s) from rfl]
  rw [quadraticExteriorRead_signedSum D α colors hβ p hp s]
  simp only [F, Finset.sum_mul, mul_assoc]
  refine Finset.sum_congr rfl fun q _ => ?_
  ring

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
