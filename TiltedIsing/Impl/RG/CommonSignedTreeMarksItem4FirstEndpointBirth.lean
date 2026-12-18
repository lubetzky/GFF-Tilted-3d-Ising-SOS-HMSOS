-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4FirstRootEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4MarkedLift

/-! # The shell-zero endpoint replacement envelope -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric
open scoped ENNReal

private def item4_endpointContractAddress {I M : Type} :
    EndpointMarkStepIx I M → ContractIx (I ⊕ M)
  | .inl i => .inl (.inr i)
  | .inr (.inl a) => .inr (.inl (a.1, .inr a.2))
  | .inr (.inr ⟨n, d, slot, mark, ch⟩) =>
    .inr (.inr ⟨n, d, singleMarkChildren Sum.inl Sum.inr slot mark ch⟩)

private theorem item4_endpointContractAddress_injective {I M : Type} :
    Function.Injective (item4_endpointContractAddress (I := I) (M := M)) := by
  have hbranch {n : ℕ} {slot slot' : Fin (n + 1)} {m m' : M} {ch ch' : Fin n → I}
      (h : singleMarkChildren Sum.inl Sum.inr slot m ch =
        singleMarkChildren Sum.inl Sum.inr slot' m' ch') :
      slot = slot' := by
    by_contra hne
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne
    have he' := congrFun h slot
    have hr : singleMarkChildren Sum.inl Sum.inr slot' m' ch' slot = Sum.inl (ch' j) := by
      rw [← hj]
      exact Fin.insertNth_apply_succAbove _ _ _ j
    rw [hr] at he'
    have hl : singleMarkChildren Sum.inl Sum.inr slot m ch slot = Sum.inr m :=
      Fin.insertNth_apply_same _ _ _
    rw [hl] at he'
    exact Sum.inr_ne_inl he'
  intro a b h
  rcases a with a | (⟨d, a⟩ | ⟨n, d, slot, m, ch⟩) <;>
    rcases b with b | (⟨d', b⟩ | ⟨n', d', slot', m', ch'⟩) <;>
    simp only [item4_endpointContractAddress, Sum.inl.injEq, Sum.inr.injEq,
      Sum.inl_ne_inr, Sum.inr_ne_inl, Prod.mk.injEq] at h
  · exact congrArg Sum.inl h
  · obtain ⟨rfl, rfl⟩ := h
    rfl
  obtain ⟨hn, he⟩ := Sigma.mk.inj_iff.mp h
  subst n'
  have he' := eq_of_heq he
  obtain ⟨rfl, hc⟩ := Prod.mk.inj he'
  have hs := hbranch hc
  subst slot'
  have hm : m = m' := by
    have hh := congrFun hc slot
    simpa only [singleMarkChildren, Fin.insertNth_apply_same, Sum.inr.injEq] using hh
  have hch : ch = ch' := by
    funext j
    have hh := congrFun hc (slot.succAbove j)
    simpa only [singleMarkChildren, Fin.insertNth_apply_succAbove, Sum.inl.injEq] using hh
  subst m'
  subst ch'
  rfl

private theorem item4_endpointContractAddress_term {p : Fin 2 → ℝ × ℝ} {I M : Type}
    (K : I → JetKernel p) (L : M → JetKernel p) (g : JetKernelOneStepPairingData p)
    (i : EndpointMarkStepIx I M) :
    let U : KernelRoots p := ⟨I, K, fun _ => false⟩
    let R : KernelRoots p := ⟨I ⊕ M, Sum.elim K L, fun _ => false⟩
    (R.contract g).term (item4_endpointContractAddress i) = U.endpointMarkedContract g L i := by
  rcases i with i | (i | ⟨n, d, slot, m, ch⟩)
  · rfl
  · rfl
  have h : (fun k => Sum.elim K L (singleMarkChildren Sum.inl Sum.inr slot m ch k)) =
      singleMarkChildren K L slot m ch := by
    funext k
    refine Fin.succAboveCases slot ?_ (fun j => ?_) k
    · simp only [singleMarkChildren, Fin.insertNth_apply_same, Sum.elim_inr]
    · simp only [singleMarkChildren, Fin.insertNth_apply_succAbove, Sum.elim_inl]
  change
    (JetKernel.oneStepColorContraction g (n + 2) d
      (fun k => Sum.elim K L (singleMarkChildren Sum.inl Sum.inr slot m ch k))).smul
      ((n + 2).factorial : ℂ)⁻¹ =
    (JetKernel.oneStepColorContraction g (n + 2) d (singleMarkChildren K L slot m ch)).smul
      ((n + 2).factorial : ℂ)⁻¹
  rw [h]

/-- A genuine shell-zero endpoint replacement keeps its selected child
slot. The common envelope is the restriction of the ordinary counted
envelope on the disjoint union of ordinary and distinguished inputs. -/
theorem item4_firstEndpointBirthEnvelope_of_degreeEnvelope
    {p : Fin 2 → ℝ × ℝ} {I M Y : Type} (U : Set Y)
    (K : I ⊕ M → Y → JetKernel p) (g : Y → JetKernelOneStepPairingData p)
    {κ b s c₁ cΓ : ℝ} (hb : 0 < b) (hs : 0 < s) (hκ : 0 ≤ κ)
    (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ)
    (hSelf : 1 / Real.sqrt 2 + Real.sqrt cΓ / b ≤ 4 / 5)
    (hBranch : 1 / Real.sqrt 2 + 4 * (Real.sqrt cΓ / b) ≤ 1)
    (hG : ∀ y ∈ U, Nonempty (JetKernelTreeShellControl (g y)
      (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ))
    (A : I ⊕ M → ℕ → ℝ) (hA : ∀ i n, 0 ≤ A i n) (hAs : ∀ i, Summable (A i))
    (m : ℝ) (hm : 0 ≤ m) (hsmall : (c₁ / cΓ) * m ≤ 1)
    (hMass : (∑' i, ENNReal.ofReal (∑' n, A i n)) ≤ ENNReal.ofReal m)
    (hK : ∀ y ∈ U, ∀ i n, item4JoinedDegreeMass (K i y) κ b s n ≤ ENNReal.ofReal (A i n)) :
    ∃ w : EndpointMarkStepIx I M → ℝ, (∀ i, 0 ≤ w i) ∧ Summable w ∧
      ∀ y ∈ U, ∀ i, let R : KernelRoots p := ⟨I, fun a => K (.inl a) y, fun _ => false⟩
        (wickJoinedReweight (R.endpointMarkedContract (g y) (fun a => K (.inr a) y) i)
          κ s).pretrimNorm κ b s ≤ ENNReal.ofReal (w i) := by
  obtain ⟨w, hw₀, hw, _, hval⟩ := item4_firstContract_envelope_of_degreeEnvelope U K (fun _ => false) g
    hb hs hκ hc₁ hcΓ hSelf hBranch hG A hA hAs m hm hsmall hMass hK
  refine ⟨w ∘ item4_endpointContractAddress, fun i => hw₀ _, hw.comp_injective
    item4_endpointContractAddress_injective, ?_⟩
  intro y hy i R
  have he := item4_endpointContractAddress_term (fun a => K (.inl a) y)
    (fun a => K (.inr a) y) (g y) i
  have hfun : Sum.elim (fun a => K (.inl a) y) (fun a => K (.inr a) y) = fun a => K a y := by
    funext a
    cases a <;> rfl
  rw [hfun] at he
  rw [← he]
  exact hval y hy (item4_endpointContractAddress i)

end TiltedIsing.Impl.RG.Packet3
