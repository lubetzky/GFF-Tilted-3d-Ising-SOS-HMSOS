-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityCurvatureEndpointSupport
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnaryCovarianceRequest
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5LocalSource
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsSourceSampling

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- Each selected singleton trim probe kills the prescribed local source
carry. The derivative carry excludes the zero jet, and a Taylor probe
at the supported relative position has zero Taylor monomial. -/
theorem Item5SourceTrimAddress.probe_eval_singletonLocal_eq_zero
    (D : KernelChart) (j : ℕ) (e : CoefficientRgEdge) (γ : Fin 2 → Fin 2 → ℂ)
    (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt)
    (Z : Item5SamplingWindow) (i : Item5SourceTrimAddress)
    (hi : i ∈ window Z (e, []) n) :
    (probe D j (e, []) n a x i).eval (fun _ => sourceLocal e γ) = 0 := by
  classical
  rcases i with _ | ⟨π, i⟩
  · have hn : n ≠ 2 := by
      intro hn
      simp only [window, hn, true_and, ite_true, Finset.inl_mem_disjSum, Finset.notMem_empty] at hi
    simp only [probe, Item5WeightedProbe.eval]
    rw [show sourceLocal e γ n a x = 0 from dite_eq_right hn, mul_zero]
  · by_cases hn : n = 2
    · subst n
      rcases i with _ | ⟨y, l, m, z⟩
      · change (bilinearProbe D j e a x π (.inl ())).eval (fun _ => sourceLocal e γ) = 0
        by_cases h : (fun i => (a (π i)).2) = fun _ => JetMultiIndex.zero
        · simp [bilinearProbe, Item5WeightedProbe.eval, h]
        · have hzero := item5_sourceLocal_eq_zero_of_unsupported e γ (a ∘ π) (x ∘ π)
            (fun hs => h hs.1)
          simp only [bilinearProbe, Item5WeightedProbe.eval, hzero, mul_zero]
      · change (bilinearProbe D j e a x π (.inr (y, l, m, z))).eval
          (fun _ => sourceLocal e γ) = 0
        by_cases hy : y = 0
        · subst y
          have hOrder : 0 < (JetMultiIndex.unit m).order := by fin_cases m <;> decide
          have hRow : @sourceBilinearRow D.sampler D.shell j 0 l m z = 0 := by
            change jetTaylorMonomial 0 (JetMultiIndex.unit m) * _ = 0
            rw [jetTaylorMonomial_zero _ hOrder, zero_mul]
          simp only [bilinearProbe, Item5WeightedProbe.eval, hRow, ite_self, mul_zero, zero_mul]
        · have hzero := item5_sourceLocal_eq_zero_of_unsupported e γ
            (fun t => ((a (π t)).1, JetMultiIndex.zero)) (fun t => y t + anchor e) (by
              intro hs
              apply hy
              funext t
              apply add_right_cancel (b := anchor e)
              simpa only [Pi.zero_apply, zero_add] using congrFun hs.2 t)
          simp only [bilinearProbe, Item5WeightedProbe.eval, hzero, mul_zero]
    · simp only [probe, dite_eq_right hn, Item5WeightedProbe.eval, zero_mul]

/-- In a unary covariance row the contracted local source vanishes by
degree. Every nonzero coefficient inherits an ordinary endpoint from
the actual new-side source remainder, at its original query. -/
theorem Item5CenteredAddress.hasOrdinaryEndpoint_of_unaryCovariance
    {D : KernelChart} {j : ℕ} {e : SourceWord} (he : e ≠ [])
    (d : JetKernelOneStepCanonicalSelfIndex) (addr : Item5CenteredAddress d.datum.family e)
    (H H' : Hist j) (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (l : Fin d.datum.external → JetLeg) (x : Fin d.datum.external → Pt)
    (hc : addr.2.2.2.1 0 (Finset.mem_univ 0) = .regular)
    (k : Fin addr.2.1.1.val.toList.length ⊕
      (Fin (d.datum.pairs - addr.2.1.1.val.toList.length) ×
        Fin (d.datum.pairs - addr.2.1.1.val.toList.length)))
    (hk : addr.2.2.2.2 = .inr k)
    (old new marked : Item5RemainderSlot → Item5AddressFamily) (F : Item5Cutoff)
    (hEndpoint : (new (addr.childSlot l x 0)).HasOrdinaryEndpoint F) :
    (addr.addressChildren (D := D) H H' Γ Γ' d.datum.mask g g' l x old new marked).HasOrdinaryEndpoint F := by
  rw [addr.addressChildren_unary_positive_eq (D := D) he H H' Γ Γ' d.datum.mask g g' l x
    old new marked]
  apply Item5AddressFamily.HasOrdinaryEndpoint.scale
  apply Item5AddressFamily.hasOrdinaryEndpoint_product_of_child _ _ 0
  rw [addr.childRequests_unaryCovariance_eq_newRemainder (D := D) he d H H' Γ Γ' l x hc k hk]
  apply item5_addressList_hasEndpoint_of_requests
  intro request hRequest
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hRequest
  rcases hRequest with rfl | rfl
  · intro _ _ hz
    exact (hz rfl).elim
  · exact hEndpoint.scale _

end TiltedIsing.Impl.RG.Packet3
