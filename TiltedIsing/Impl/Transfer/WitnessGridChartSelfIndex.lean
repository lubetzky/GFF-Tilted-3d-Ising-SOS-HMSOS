-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepCanonicalSelf
import Mathlib.Tactic

/-! # The contracted part of the one-input quotient shell -/

public section
namespace TiltedIsing.Impl.Transfer
open RG

private theorem oneInput_occurrences (d : JetKernelOneStepColorDatum 1) :
    d.degree 0 + 2 = d.pairs + d.pairs + d.retained 0 := by
  have h := d.total_degree
  rw [d.external_eq, Fin.sum_univ_one, Fin.sum_univ_one] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
private theorem canonicalSelfDatum_injective :
    Function.Injective JetKernelOneStepCanonicalSelfIndex.datum := by
  rintro ⟨f, ⟨c, hc⟩, S, ⟨b, hb⟩⟩ ⟨g, ⟨e, he⟩, T, ⟨a, ha⟩⟩ h
  have hfg : f = g := congrArg (fun d : JetKernelOneStepColorDatum 1 => d.degree 0) h
  subst g
  have hce : f - c = f - e :=
    congrArg (fun d : JetKernelOneStepColorDatum 1 => d.retained 0) h
  have hc' := Finset.mem_range.mp hc
  have he' := Finset.mem_range.mp he
  have hce' : c = e := by omega
  subst e
  change jetKernelOneStepDatumOfFiber (by omega) (fun _ => f) (fun _ => f - c) S ⟨b, hb⟩ =
    jetKernelOneStepDatumOfFiber (by omega) (fun _ => f) (fun _ => f - c) T ⟨a, ha⟩ at h
  have hS : S = T := by
    let L (ds : Fin 1 → ℕ) := Σ es : Fin 1 → ℕ,
      JetKernelOneStepSelections (fun j => ds j + 2) es
    have hh := congrArg (fun d : JetKernelOneStepColorDatum 1 =>
      (⟨d.degree, d.retained, d.selection⟩ : Σ ds, L ds)) h
    change (⟨fun _ => f, fun _ => f - c, S⟩ : Σ ds, L ds) =
      ⟨fun _ => f, fun _ => f - c, T⟩ at hh
    have ht : (⟨fun _ => f - c, S⟩ : L (fun _ => f)) = ⟨fun _ => f - c, T⟩ :=
      eq_of_heq (Sigma.mk.inj_iff.mp hh).2
    exact eq_of_heq (Sigma.mk.inj_iff.mp ht).2
  subst T
  have hb' : b = a := by
    have h' := congrArg (fun d : JetKernelOneStepColorDatum 1 =>
      (⟨d.degree, d.color⟩ : Σ ds : Fin 1 → ℕ, (i : Fin 1) → Fin (ds i + 2) → Bool)) h
    exact eq_of_heq (Sigma.mk.inj_iff.mp h').2
  subst a
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem canonicalSelfDatum_surjective (d : JetKernelOneStepColorDatum 1) (hp : 0 < d.pairs) :
    ∃ z : JetKernelOneStepCanonicalSelfIndex, z.datum = d := by
  have hle : d.retained 0 ≤ d.degree 0 := by
    have h := oneInput_occurrences d
    omega
  rcases d with ⟨hpos, degree, retained, S, b, hbal, hretained, heven⟩
  change retained 0 ≤ degree 0 at hle
  generalize hf : degree 0 = f at hle
  generalize he : retained 0 = e at hle
  have hd : degree = fun _ => f := funext (fun j => (congrArg degree (Subsingleton.elim j 0)).trans hf)
  have hc : f - e < f + 1 := by omega
  have hr : retained = fun _ => f - (f - e) := by
    funext j
    rw [Subsingleton.elim j (0 : Fin 1), he, Nat.sub_sub_self hle]
  subst degree
  subst retained
  refine ⟨⟨f, ⟨f - e, Finset.mem_range.mpr hc⟩, S, ⟨b, hbal, hretained, heven⟩⟩, rfl⟩

/-- Every canonical one-input datum with a contraction is indexed
exactly once by the bulk self-contraction carrier. The complement is
the pairless carry sector. -/
noncomputable def witnessGridCanonicalSelfEquiv :
    JetKernelOneStepCanonicalSelfIndex ≃ {d : JetKernelOneStepColorDatum 1 // 0 < d.pairs} :=
  Equiv.ofBijective (fun z => ⟨z.datum, z.pairs_pos⟩)
    ⟨fun _ _ h => canonicalSelfDatum_injective (congrArg Subtype.val h),
      fun d => (canonicalSelfDatum_surjective d.val d.property).imp
        (fun _ h => Subtype.ext h)⟩

/-- The equivalence preserves the selected occurrence and colour datum. -/
theorem witnessGridCanonicalSelfEquiv_apply (z : JetKernelOneStepCanonicalSelfIndex) :
    (witnessGridCanonicalSelfEquiv z).val = z.datum := by
  unfold witnessGridCanonicalSelfEquiv
  let f (w : JetKernelOneStepCanonicalSelfIndex) :
      {d : JetKernelOneStepColorDatum 1 // 0 < d.pairs} := ⟨w.datum, w.pairs_pos⟩
  have hf : Function.Bijective f :=
    ⟨fun _ _ h => canonicalSelfDatum_injective (congrArg Subtype.val h),
      fun d => (canonicalSelfDatum_surjective d.val d.property).imp
        (fun _ h => Subtype.ext h)⟩
  exact congrArg Subtype.val (congrFun (Equiv.coe_ofBijective f hf) z)

/-- The one-input datum with no contracted pair retains every original
slot. Its mask can therefore be summed on the unchanged input word. -/
theorem witnessGridPairlessSelection_eq_univ (d : JetKernelOneStepColorDatum 1)
    (hp : d.pairs = 0) : (d.selection 0).val = Finset.univ := by
  have hcount := oneInput_occurrences d
  rw [hp, add_zero, zero_add] at hcount
  apply Finset.eq_univ_of_card
  rw [(d.selection 0).property, Fintype.card_fin]
  exact hcount.symm

end TiltedIsing.Impl.Transfer
