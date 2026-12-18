-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioMarkFibre
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioReceivingAdd
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioMarkFibre
import TiltedIsing.Impl.RG.JetKernelUntrimmedSeries
import Mathlib.Tactic

/-! # Signed fibres through all three receiving constructors -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

private def forgetMarkSlowEquiv {I J : Type} (f : J → I) (i : I) :
    {m // printedFixedRatioForgetMarkStep f m = .inl i} ≃ {m // f m = i} where
  toFun m := by
    rcases m with ⟨m | m, hm⟩
    · exact ⟨m, Sum.inl.inj hm⟩
    · rcases m with ⟨_, _⟩ | ⟨_, _, _, _, _⟩ <;> exact (Sum.inr_ne_inl hm).elim
  invFun m := ⟨.inl m.val, congrArg Sum.inl m.property⟩
  left_inv := by
    rintro ⟨m | (⟨_, _⟩ | ⟨_, _, _, _, _⟩), hm⟩
    · rfl
    · exact (Sum.inr_ne_inl hm).elim
    · exact (Sum.inr_ne_inl hm).elim
  right_inv := by rintro ⟨m, _⟩; rfl

private def forgetMarkUnaryEquiv {I J : Type} (f : J → I)
    (d : JetKernelOneStepCanonicalSelfIndex) (i : I) :
    {m // printedFixedRatioForgetMarkStep f m = .inr (.inl (d, .inr i))} ≃
      {m // f m = i} where
  toFun m := by
    rcases m with ⟨m | (⟨e, m⟩ | ⟨_, _, _, _, _⟩), hm⟩
    · exact (Sum.inl_ne_inr hm).elim
    · exact ⟨m, Sum.inr.inj (congrArg Prod.snd (Sum.inl.inj (Sum.inr.inj hm)))⟩
    · exact (Sum.inr_ne_inl (Sum.inr.inj hm)).elim
  invFun m := ⟨.inr (.inl (d, m.val)), by rw [printedFixedRatioForgetMarkStep, m.property]⟩
  left_inv := by
    rintro ⟨m | (⟨e, m⟩ | ⟨_, _, _, _, _⟩), hm⟩
    · exact (Sum.inl_ne_inr hm).elim
    · have he := congrArg Prod.fst (Sum.inl.inj (Sum.inr.inj hm))
      change e = d at he
      subst e
      rfl
    · exact (Sum.inr_ne_inl (Sum.inr.inj hm)).elim
  right_inv := by rintro ⟨m, _⟩; rfl

private def forgetMarkBranchEquiv {I J : Type} (f : J → I) (r : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2)) (ch : Fin (r + 2) → Unit ⊕ I) :
    {m // printedFixedRatioForgetMarkStep f m = .inr (.inr ⟨r, d, ch⟩)} ≃
      (Σ i : Fin (r + 2), {m : J // (Sum.inr ∘ f) m = ch i}) :=
  (Equiv.mk
    (by
      rintro ⟨m | (⟨e, m⟩ | m), hm⟩
      · exact (Sum.inl_ne_inr hm).elim
      · exact (Sum.inl_ne_inr (Sum.inr.inj hm)).elim
      · exact ⟨m, Sum.inr.inj hm⟩)
    (fun m => ⟨.inr (.inr m.val), congrArg Sum.inr m.property⟩)
    (by
      rintro ⟨m | (⟨_, _⟩ | m), hm⟩
      · exact (Sum.inl_ne_inr hm).elim
      · exact (Sum.inl_ne_inr (Sum.inr.inj hm)).elim
      · rfl)
    (by rintro ⟨m, _⟩; rfl)).trans (printedFixedRatioBranchFibreEquiv (Sum.inr ∘ f) r d ch)

private noncomputable def fixedRatioNormalize (ζ : ℂ) : JetKernel chartCellFermi →+ JetKernel chartCellFermi :=
  ⟨⟨fun K => K.normalize ζ, by
      apply JetKernel.ext_value
      funext n a x
      change _ * 0 = 0
      exact mul_zero _⟩,
    fun K L => by
      apply JetKernel.ext_value
      funext n a x
      exact mul_add _ _ _⟩

/-- The ordered receiving identity with an arbitrary additive map on
finite untrimmed outputs. Taking the identity map gives the terminal
raw contraction before the next receiving preparation. -/
theorem printedFixedRatioReceivingStep_fibreSum_of_additivePreparation
    (Q : JetKernelTreeNormParameters) (hκ : 0 ≤ Q.κ)
      {g : JetKernelOneStepPairingData chartCellFermi} {c₁ cΓ : ℝ}
      (S : JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ)
      (prep : JetKernel chartCellFermi → JetKernel chartCellFermi)
      (A : JetKernelFiniteInputSpace chartCellFermi (jetKernelHalfNormParameters Q) →+ JetKernel chartCellFermi)
      (hApply : ∀ v, A v = prep v.val)
      (ζ : ℂ) (hζ : ‖ζ - 1‖ ≤ 1 / 96)
      (hreserve : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / Q.ρ) ≤ 1)
      {I J : Type} (f : J → I) [∀ i, Fintype {m : J // f m = i}]
      [∀ i, Fintype {m // printedFixedRatioForgetMarkStep f m = i}]
      (C P : Unit ⊕ I → JetKernelFiniteInputSpace chartCellFermi Q)
      (M : J → JetKernelFiniteInputSpace chartCellFermi Q) :
      C (.inl ()) = P (.inl ()) →
      (∀ i, (∑ m : {m : J // f m = i}, M m.val) = P (.inr i) - C (.inr i)) →
      let next (a : Unit ⊕ I → JetKernelFiniteInputSpace chartCellFermi Q) :
          I ⊕ PrintedFastIx (Unit ⊕ I) → JetKernel chartCellFermi :=
        Sum.elim (fun i => (a (.inr i)).val.normalize ζ)
          (Sum.elim (fun p => prep ((JetKernel.oneStepCanonicalSelf g p.1 (a p.2).val).normalize ζ))
            (fun p => prep (((JetKernel.oneStepColorContraction g (p.1 + 2) p.2.1
              (fun i => (a (p.2.2 i)).val)).smul ((Nat.factorial (p.1 + 2) : ℂ)⁻¹)).normalize ζ)))
      let mark :=
        Sum.elim (fun m => (M m).val.normalize ζ)
          (Sum.elim
            (fun p : JetKernelOneStepCanonicalSelfIndex × J =>
              prep ((JetKernel.oneStepCanonicalSelf g p.1 (M p.2).val).normalize ζ))
            (fun p => prep (preparedParentMixedBranchTerm g (fun i => (C i).val)
              (fun i => (P i).val) (fun m => (M m).val) ζ p)))
      ∀ i, ∑ m : {m // printedFixedRatioForgetMarkStep f m = i}, mark m.val =
        next P i - next C i := by
  intro hFresh hF next mark i
  let W := JetKernelFiniteInputSpace chartCellFermi Q
  let val : W →+ JetKernel chartCellFermi := ⟨⟨fun K => K.val, rfl⟩, fun _ _ => rfl⟩
  cases i with
  | inl i =>
    rw [← (forgetMarkSlowEquiv f i).symm.sum_comp (fun m => mark m.val)]
    change ∑ m : {m : J // f m = i}, (fixedRatioNormalize ζ) (val (M m.val)) =
      (fixedRatioNormalize ζ) (val (P (.inr i))) - (fixedRatioNormalize ζ) (val (C (.inr i)))
    rw [← map_sub, ← map_sub, ← hF, map_sum, map_sum]
  | inr i =>
    rcases i with ⟨d, u | i⟩ | ⟨r, d, ch⟩
    · classical
      let : IsEmpty {m // printedFixedRatioForgetMarkStep f m = .inr (.inl (d, .inl u))} :=
        ⟨by
          rintro ⟨m | (⟨e, m⟩ | ⟨_, _, _, _, _⟩), hm⟩
          · exact Sum.inl_ne_inr hm
          · exact Sum.inr_ne_inl (congrArg Prod.snd (Sum.inl.inj (Sum.inr.inj hm)))
          · exact Sum.inr_ne_inl (Sum.inr.inj hm)⟩
      rw [Finset.univ_eq_empty, Finset.sum_empty]
      cases u
      change 0 = prep ((JetKernel.oneStepCanonicalSelf g d (P (.inl ())).val).normalize ζ) -
        prep ((JetKernel.oneStepCanonicalSelf g d (C (.inl ())).val).normalize ζ)
      rw [hFresh, sub_self]
    · rw [← (forgetMarkUnaryEquiv f d i).symm.sum_comp (fun m => mark m.val)]
      let T := (ContinuousMultilinearMap.ofSubsingleton ℂ _ _ (0 : Fin 1)).symm
        (S.selfDatumUntrimmedContinuous Q hκ (1 / 96) ζ le_rfl hζ hreserve d)
      have hT (K : W) : (T K).val = (JetKernel.oneStepCanonicalSelf g d K.val).normalize ζ := by
        change S.vertexNormalized Q d.datum ζ (fun _ => K) = _
        exact S.vertexNormalized_unary_apply Q d.datum ζ K
      change ∑ m : {m : J // f m = i}, prep ((JetKernel.oneStepCanonicalSelf g d (M m.val).val).normalize ζ) =
        prep ((JetKernel.oneStepCanonicalSelf g d (P (.inr i)).val).normalize ζ) -
        prep ((JetKernel.oneStepCanonicalSelf g d (C (.inr i)).val).normalize ζ)
      simp_rw [← hT, ← hApply]
      change ∑ m : {m : J // f m = i}, A (T (M m.val)) = A (T (P (.inr i))) - A (T (C (.inr i)))
      rw [← map_sub, ← map_sub, ← hF, map_sum, map_sum]
    · classical
      have hf' (i : Unit ⊕ I) : Finite {m : J // (Sum.inr ∘ f) m = i} := by
        cases i with
        | inl u =>
          exact Finite.of_injective (fun _ => PUnit.unit)
            (fun m => (Sum.inr_ne_inl m.property).elim)
        | inr i =>
          exact Finite.of_injective (fun m => (⟨m.val, Sum.inr.inj m.property⟩ : {m // f m = i}))
            (fun _ _ h => Subtype.ext (congrArg (fun m : {m : J // f m = i} => m.val) h))
      let (i : Fin (r + 2)) : Fintype {m : J // (Sum.inr ∘ f) m = ch i} :=
        @Fintype.ofFinite _ (hf' (ch i))
      rw [← (forgetMarkBranchEquiv f r d ch).symm.sum_comp (fun m => mark m.val),
        Fintype.sum_sigma]
      have hM (a : Unit ⊕ I) [Fintype {m : J // (Sum.inr ∘ f) m = a}] :
          (∑ m : {m : J // (Sum.inr ∘ f) m = a}, M m.val) = P a - C a := by
        cases a with
        | inl u =>
          let : IsEmpty {m : J // (Sum.inr ∘ f) m = .inl u} := ⟨fun m => Sum.inr_ne_inl m.property⟩
          cases u
          rw [Finset.univ_eq_empty, Finset.sum_empty, hFresh, sub_self]
        | inr j =>
          let e : {m : J // (Sum.inr ∘ f) m = (Sum.inr j : Unit ⊕ I)} ≃ {m : J // f m = j} :=
            ⟨fun m => ⟨m.val, Sum.inr.inj m.property⟩, fun m => ⟨m.val, congrArg Sum.inr m.property⟩,
              fun _ => rfl, fun _ => rfl⟩
          exact (e.sum_comp (fun m : {m : J // f m = j} => M m.val)).trans (hF j)
      exact (printedFixedRatioBranch_difference_of_fibres Q S hκ (1 / 96) ζ le_rfl hζ hreserve
        r d ch (Sum.inr ∘ f) C P M (fun i => hM (ch i)) prep A hApply).symm

/-- One ordered step preserves the signed fibre sum when both sides use
the same fresh quartic, pairing, normalization and receiving map. -/
theorem printedFixedRatioReceivingStep_fibreSum :
    ∃ cap : ℝ, 0 < cap ∧
    ∀ (D : InfraredShellData) (l : ℕ) (Q : JetKernelTreeNormParameters)
      (hs : Q.s = infraredScale D l) (hκ : 0 < Q.κ) (hcap : Q.κ ≤ cap)
      {g : JetKernelOneStepPairingData chartCellFermi} {c₁ cΓ : ℝ}
      (S : JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ)
      (ζ : ℂ) (hζ : ‖ζ - 1‖ ≤ 1 / 96)
      (hreserve : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / Q.ρ) ≤ 1)
      {I J : Type} (forget : J → I) [∀ i, Fintype {m : J // forget m = i}]
      [∀ i, Fintype {m // printedFixedRatioForgetMarkStep forget m = i}]
      (C P : Unit ⊕ I → JetKernelFiniteInputSpace chartCellFermi Q)
      (M : J → JetKernelFiniteInputSpace chartCellFermi Q),
      C (.inl ()) = P (.inl ()) →
      (∀ i, (∑ m : {m : J // forget m = i}, M m.val) = P (.inr i) - C (.inr i)) →
      let prep := printedPreparedReceivingRepresentative D (l + 1)
      let next (a : Unit ⊕ I → JetKernelFiniteInputSpace chartCellFermi Q) :
          I ⊕ PrintedFastIx (Unit ⊕ I) → JetKernel chartCellFermi :=
        Sum.elim (fun i => (a (.inr i)).val.normalize ζ)
          (Sum.elim (fun p => prep ((JetKernel.oneStepCanonicalSelf g p.1 (a p.2).val).normalize ζ))
            (fun p => prep (((JetKernel.oneStepColorContraction g (p.1 + 2) p.2.1
              (fun i => (a (p.2.2 i)).val)).smul ((Nat.factorial (p.1 + 2) : ℂ)⁻¹)).normalize ζ)))
      let mark :=
        Sum.elim (fun m => (M m).val.normalize ζ)
          (Sum.elim
            (fun p : JetKernelOneStepCanonicalSelfIndex × J =>
              prep ((JetKernel.oneStepCanonicalSelf g p.1 (M p.2).val).normalize ζ))
            (fun p => prep (preparedParentMixedBranchTerm g (fun i => (C i).val)
              (fun i => (P i).val) (fun m => (M m).val) ζ p)))
      ∀ i, ∑ m : {m // printedFixedRatioForgetMarkStep forget m = i}, mark m.val =
        next P i - next C i := by
  obtain ⟨cap, hc, H⟩ := printedPreparedReceivingRepresentative_add_of_finiteAt
  refine ⟨cap, hc, ?_⟩
  intro D l Q hs hκ hcap g c₁ cΓ S ζ hζ hres I J f fᵢ fₙ C P M hFresh hF prep next mark i
  let X := JetKernelFiniteInputSpace chartCellFermi (jetKernelHalfNormParameters Q)
  have hf (K : X) : K.val.FiniteAt Q.κ Q.ρ (infraredScale D (l + 1)) := by
    rw [infraredScale_succ, ← hs]
    exact K.property
  have hadd (K L : X) : prep (K + L).val = prep K.val + prep L.val :=
    H D (l + 1) hκ hcap Q.rho_pos K.val L.val (hf K) (hf L)
  have hz : prep (0 : X).val = 0 := by
    have h := hadd 0 0
    rw [zero_add] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  let A : X →+ JetKernel chartCellFermi := ⟨⟨fun K => prep K.val, hz⟩, hadd⟩
  exact printedFixedRatioReceivingStep_fibreSum_of_additivePreparation Q hκ.le S prep A
    (fun _ => rfl) ζ hζ hres f C P M hFresh hF i

end TiltedIsing.Impl.Reference.GMT17Printed
