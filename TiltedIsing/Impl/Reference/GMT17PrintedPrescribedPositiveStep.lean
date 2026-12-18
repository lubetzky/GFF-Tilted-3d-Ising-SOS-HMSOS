-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedStepChargeInverse
import all TiltedIsing.Impl.Reference.GMT17NativePreparedParentCanonicalTest
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedUnary
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingFibreTransport
import TiltedIsing.Impl.Reference.GMT17PrintedDressingDomain
import TiltedIsing.Impl.RG.JetKernelOneStepWickClassSeries
import Mathlib.Tactic

/-! # Existence of the printed successor on guarded prescribed histories -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

/-- The norm of each signed fibre sum is bounded by the fibre's share
of the original summable mass. -/
private theorem printed_summable_norm_of_fibres {I T U : Type} (tag : I → T)
    (embed : U → T) (he : Function.Injective embed) (f : I → ℂ) (g : U → ℂ)
    (hf : Summable fun i => ‖f i‖)
    (hg : ∀ u, HasSum (fun i : {i : I // tag i = embed u} => f i.val) (g u)) :
    Summable (fun u => ‖g u‖) := by
  have hm := (hf.hasSum.tsum_fiberwise tag).summable.comp_injective he
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hm
  intro u
  rw [← (hg u).tsum_eq]
  exact norm_tsum_le_tsum_norm (hf.subtype _)

/-- Every small positive-shell prescribed prefix inside the incoming
ratio guard has a printed successor. The outer sum in (6.57) uses
the norms of the original receiving addresses and the signed fibre
identification, for the prescribed histories of Lemma 5.23 [`lem:reference-localization-comparison`]. -/
theorem printedPositiveStep_exists_of_guard_uniform (D : InfraredShellData) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (a : ℝ) (w z : ℕ → ℝ) (η : ℝ) (j : ℕ),
      0 ≤ η → η ≤ ε → |a| ≤ η → w 0 = bareCoordinate a → z 0 = 0 →
      (∀ i ≤ j + 1, |w i| ≤ η) → (∀ i ≤ j + 1, |z i| ≤ 1 / 96) →
      ∃ V : Action (j + 2), Functional.Step a (j + 1) (fun i => (w i, z i)) V := by
  obtain ⟨ε₀, hε₀, H₀⟩ := printedPreparedReceivingRoots_incomingClasses_uniform D
  obtain ⟨κ, b, C, r, c₁, cΓ, hκ, hb, hC, hr, _, hc₁, hcΓ, hreserve, Hmass⟩ :=
    printedPreparedReceivingRoots_joinedMass_withPositiveShellControl D
  let lam := c₁ / cΓ
  let ε := min ε₀ (min r (1 / (1 + lam * C)))
  have hlam : 0 ≤ lam := div_nonneg hc₁.le hcΓ.le
  refine ⟨ε, lt_min hε₀ (lt_min hr (by positivity)), ?_⟩
  intro a w z η j hη hηε ha hw₀ hz₀ hw hz
  let s : ShellHistory (j + 1) := fun i => (w i, z i)
  let R := printedPreparedReceivingRoots D a w z j
  let O := (R.insert (preparedParentPrintedQuarticKernel D (j + 1) (w (j + 1)))).contract
    ((chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s))
  let w' k := if k ≤ j + 1 then w k else 0
  let z' k := if k ≤ j + 1 then z k else 0
  have hw' k : |w' k| ≤ η := by
    by_cases hk : k ≤ j + 1
    · simpa only [w', ite_eq_left hk] using hw k hk
    · simpa only [w', ite_eq_right hk, abs_zero] using hη
  have hz' k : |z' k| ≤ 1 / 96 := by
    by_cases hk : k ≤ j + 1
    · simpa only [z', ite_eq_left hk] using hz k hk
    · norm_num [z', hk]
  have hw'₀ : w' 0 = bareCoordinate a := (ite_eq_left (Nat.zero_le _)).trans hw₀
  have hz'₀ : z' 0 = 0 := (ite_eq_left (Nat.zero_le _)).trans hz₀
  have hR : printedPreparedReceivingRoots D a w' z' j = R :=
    printedPreparedReceivingRoots_congr_prefix D a j
      (fun k hk => ite_eq_left (hk.trans (Nat.le_succ _))) (fun k hk => ite_eq_left hk)
  have hhist : (fun i : Fin (j + 2) => (w' i, z' i)) = s := by
    funext i
    exact Prod.ext (ite_eq_left (by omega : i.val ≤ j + 1)) (ite_eq_left (by omega : i.val ≤ j + 1))
  have hηr := hηε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsmall : lam * (C * η) ≤ 1 := by
    have H := (le_div_iff₀ (by positivity : 0 < 1 + lam * C)).mp
      (hηε.trans ((min_le_right _ _).trans (min_le_right _ _)))
    nlinarith only [H, hη]
  have hm := Hmass η hη hηr a w' z' ha hz'₀ hw' hz' j
  dsimp only at hm
  have hwlast : w' (j + 1) = w (j + 1) := ite_eq_left le_rfl
  have hzlast : z' (j + 1) = z (j + 1) := ite_eq_left le_rfl
  rw [hR, hwlast, hhist] at hm
  obtain ⟨hJoined, hMass, ⟨S⟩, ⟨S₀⟩⟩ := hm
  have hreserve' := hreserve 1 (by norm_num)
  have ⟨_, hRaw⟩ := printedPrepared_rawReceivingMass_of_joinedMass D (j + 1)
    (R.insert (preparedParentPrintedQuarticKernel D (j + 1) (w (j + 1)))) _ S
    hκ.le (zero_lt_one.trans_le hb) 1 one_ne_zero (by norm_num) hreserve'
    (by positivity : 0 ≤ C * η) hsmall hJoined
  simp only [inheritedUnary_normalize_one] at hRaw
  have ht : 0 < infraredScale D (j + 2) := div_pos D.dStar.property (by positivity)
  obtain ⟨child, hIn, _⟩ := H₀ D a w' z' η hη (hηε.trans (min_le_left _ _)) ha hw'₀ hz'₀ hw' hz' j
  have hZ (i : Fin (j + 2)) : 1 + (s i).2 ≠ 0 := by
    have hh := (abs_le.mp (hz i (by omega : i.val ≤ j + 1))).1
    change 1 + z i ≠ 0
    intro he
    linarith
  have hD (i : Fin (j + 2)) : dressingDefined i.val (s i).2 := by
    have hlow := (abs_le.mp (hz i (by omega : i.val ≤ j + 1))).1
    exact fun p _ => (dressedDenominator_pos_of_positive_divisor
      (j := i.val) (z := (s i).2) (by change 0 < 1 + z i; linarith) p).ne'
  have hlast : ‖((s (Fin.last (j + 1))).2 : ℂ)‖ ≤ 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (hz (j + 1) le_rfl).trans (by norm_num)
  let Q : JetKernelTreeNormParameters :=
    ⟨0, b, infraredScale D (j + 1), zero_lt_one.trans_le hb, S₀.scale_pos⟩
  have hres : (2 : ℝ) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / Q.ρ) ≤ 1 := by
    rw [norm_one, mul_one, one_div, Real.sqrt_eq_rpow,
      ← Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ))] at hreserve'
    exact hreserve'
  let past : ShellHistory j := s ∘ Fin.castSucc
  have hPast : (fun i : Fin (j + 1) => (w' i, z' i)) = past := by
    funext i
    exact Prod.ext (ite_eq_left (by omega : i.val ≤ j + 1)) (ite_eq_left (by omega : i.val ≤ j + 1))
  rw [hPast, hzlast] at hIn
  have hin : ∃ c, PrintedPreparedSignedIncoming D a (z (j + 1)) past
      (printedPreparedReceivingRoots D a w' z' j) c := ⟨child, hIn⟩
  obtain ⟨child, hIn⟩ := hR ▸ hin
  have hInit : s 0 = (bareCoordinate a, 0) := Prod.ext hw₀ hz₀
  have hOut := printedPreparedOutput_hasSum_of_signedIncoming D a s hInit
    (fun i => hz i (by omega)) hZ hD R Q S₀ rfl hres _ (by positivity) hsmall child hIn
    ((ENNReal.tsum_le_tsum fun _ => JetKernel.normAt_le_of_spatialWeight_le _
      S₀.scale_pos.le hκ.le).trans hMass)
  refine ⟨fun d q => ∑' τ : GN (j + 1) d, Functional.treeValue a (j + 1) s d τ q, hD, ?_⟩
  intro d q
  refine (printedTreeValue_summable_of_chargeSums a (j + 1) d s ?_ q).hasSum
  intro p
  classical
  let tag := printedPreparedOutputTree child
  let embed (τ : GN (j + 1) d) : Unit ⊕ ShellTree (j + 1) := τ.map (fun _ => ()) id
  have he : Function.Injective embed := by
    rintro (e | t) (e' | t') h
    · congr
      exact Subsingleton.elim _ _
    · cases h
    · cases h
    · exact congrArg Sum.inr (Sum.inr.inj h)
  have hAbs := lowForm_sectorMass_bound O.term hκ.le (zero_lt_one.trans_le hb) ht hRaw
    (2 * d) (preparedParentCellProbe D p) (preparedParentCellProbe_summableFirst D (by omega) p)
  have hg := printed_summable_norm_of_fibres tag embed he _ _ hAbs (hOut d p)
  let c := printedPreparedFibreFactor (2 * (d + 1))
  have hc : c ≠ 0 := by
    unfold c printedPreparedFibreFactor
    exact inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero (2 * (d + 1)))
  apply ((Summable.of_norm hg).mul_left c⁻¹).congr
  intro τ
  have hf : preparedParentSampledForestFibre D a j s d p τ =
      ∑ γ : Fin (2 * (d + 1)) → Fin 4,
        Functional.treeValue a (j + 1) s d τ (preparedParentChargeProbe p γ) := by
    have hzlt := hlast.trans_lt (by norm_num : (1 / 2 : ℝ) < 1)
    rw [preparedParentSampledForestFibre_eq D a j s hzlt,
      preparedParentChargeForestFibre_eq_of_guards a j s hZ hD hzlt]
    unfold preparedParentChargeFibre
    apply Finset.sum_congr rfl
    intro γ _
    rcases τ with h | τ
    · rfl
    · exact (τ.hasSum_foldedParentSymbol a (j + 1) s hZ hD hzlt d
        (preparedParentChargeProbe p γ)).tsum_eq.symm
  change c⁻¹ * (c * preparedParentSampledForestFibre D a j s d p τ) = _
  rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul, hf]

end TiltedIsing.Impl.Reference.GMT17Printed
