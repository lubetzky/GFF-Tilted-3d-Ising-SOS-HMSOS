-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingFibreTransport
import all TiltedIsing.Impl.Reference.GMT17NativePreparedParentCanonicalTest
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingFreshSelf
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedUnary
import TiltedIsing.Impl.RG.JetKernelOneStepWickClassSeries
import Mathlib.Tactic

/-! # The summed printed endpoint on the actual positive-shell addresses -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

private theorem printedFreshOutput_lowForm_zero_of_degree_ne
    (D : InfraredShellData) (j : ℕ) (s : ShellHistory (j + 1))
    (hz : ‖((s (Fin.last (j + 1))).2 : ℂ)‖ ≤ 1 / 2)
    (R : KernelRoots chartCellFermi) (child : R.Ix → ShellTree j)
    (d : ℕ) (hd : d ≠ 1) (q : Probe (j + 2) (2 * (d + 1))) :
    let O := (R.insert (preparedParentPrintedQuarticKernel D (j + 1) (s (Fin.last (j + 1))).1)).contract
      ((chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s))
    ∀ i : O.Ix, printedPreparedOutputTree child i = .inl () →
      (O.term i).lowForm (2 * d) (preparedParentCellProbe D q) = 0 := by
  intro O i hi
  rcases i with (⟨⟩ | i) | (⟨e, ⟨⟩ | i⟩ | i)
  · have hdeg : 2 * d + 2 ≠ 4 := by omega
    have hzero (a : Fin (2 * d + 2) → JetLeg) (x : Fin (2 * d + 2) → Position) :
        (O.term (.inl (.inl ()))).value (2 * d + 2) a x = 0 := by
      change (preparedParentPrintedQuarticKernel D (j + 1) (s (Fin.last (j + 1))).1).value
        (2 * d + 2) a x = 0
      exact freshQuartic_degree D (j + 1) _ _ a x hdeg
    simp only [JetKernel.lowForm, hzero, zero_mul, tsum_zero, Finset.sum_const_zero, mul_zero]
  · cases hi
  · exact printedPreparedFreshSelf_contract_lowForm_eq_zero D (j + 1) (Nat.succ_pos j)
      (preparedParentCellFiniteHistory s) hz _ R e d q
  · cases hi
  · cases hi

private theorem printedTag_hasSum {j d : ℕ} {I : Type}
    (tag : I → Unit ⊕ ShellTree (j + 1)) (F : I → ℂ) (P : GN (j + 1) d → ℂ)
    {v : ℂ} (hm : Summable (fun i => ‖F i‖)) (hP : HasSum P v)
    (hF : ∀ τ : GN (j + 1) d, HasSum (fun i : {i : I // tag i = τ.map (fun _ => ()) id} => F i.val) (P τ))
    (hzero : d ≠ 1 → ∀ i, tag i = .inl () → F i = 0) : HasSum F v := by
  classical
  have grouped := hm.of_norm.hasSum.tsum_fiberwise tag
  suffices he : (∑' i, F i) = v from he ▸ hm.of_norm.hasSum
  by_cases hd : d = 1
  · subst d
    let e : GN (j + 1) 1 ≃ Unit ⊕ ShellTree (j + 1) :=
      Equiv.sumCongr
        ⟨fun _ => (), fun _ => ⟨rfl⟩, fun _ => Subsingleton.elim _ _, fun _ => rfl⟩
        (Equiv.refl _)
    have h := (e.hasSum_iff.mpr grouped).congr_fun (g := P) (fun τ => (hF τ).tsum_eq.symm)
    exact h.unique hP
  · let e : ShellTree (j + 1) ≃ GN (j + 1) d :=
      ⟨Sum.inr, Sum.elim (fun h => False.elim (hd h.down)) id, fun _ => rfl, by
        rintro (h | τ)
        · exact False.elim (hd h.down)
        · rfl⟩
    have h := e.hasSum_iff.mpr hP
    have h' := (grouped.summable.comp_injective Sum.inl_injective).tsum_sum
      (grouped.summable.comp_injective Sum.inr_injective)
    have hLeft : (∑' i : {i : I // tag i = .inl ()}, F i.val) = 0 := by
      simp only [fun i : {i : I // tag i = .inl ()} => hzero hd i.val i.property, tsum_zero]
    have hLeftSum : (∑' u : Unit, ∑' i : {i : I // tag i = .inl u}, F i.val) = 0 := by
      rw [tsum_fintype, Fintype.sum_unique, hLeft]
    rw [grouped.tsum_eq] at h'
    change (∑' i, F i) = (∑' u : Unit, ∑' i : {i : I // tag i = .inl u}, F i.val) +
      (∑' τ : ShellTree (j + 1), ∑' i : {i : I // tag i = .inr τ}, F i.val) at h'
    rw [hLeftSum, zero_add] at h'
    exact h'.trans ((h.congr_fun (fun τ => (hF (.inr τ)).tsum_eq)).tsum_eq)

/-- The complete positive-shell contraction in common packet units. The
majorant is the raw receiving mass, including the unchanged all-slow
addresses. The coefficients use a finite prescribed prefix, with no
condition on an outgoing ratio. -/
theorem printedPreparedOutput_hasSum_of_step (D : InfraredShellData) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (a : ℝ) (w z : ℕ → ℝ) (η : ℝ) (j : ℕ),
      0 ≤ η → η ≤ ε → |a| ≤ η → w 0 = bareCoordinate a → z 0 = 0 →
      (∀ i ≤ j + 1, |w i| ≤ η) → (∀ i ≤ j + 1, |z i| ≤ 1 / 96) →
      let s : ShellHistory (j + 1) := fun i => (w i, z i)
      let R := printedPreparedReceivingRoots D a w z j
      let O := (R.insert (preparedParentPrintedQuarticKernel D (j + 1) (w (j + 1)))).contract
        ((chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s))
      ∀ (V : Action (j + 2)), Functional.Step a (j + 1) s V →
        ∀ (d : ℕ) (q : Probe (j + 2) (2 * (d + 1))),
          Summable (fun i => ‖(O.term i).lowForm (2 * d) (preparedParentCellProbe D q)‖) ∧
          HasSum (fun i => (O.term i).lowForm (2 * d) (preparedParentCellProbe D q))
            (printedPreparedFibreFactor (2 * (d + 1)) *
              ∑ γ : Fin (2 * (d + 1)) → Fin 4, V d (preparedParentChargeProbe q γ)) ∧
          (JetKernel.tsum O.term).lowForm (2 * d) (preparedParentCellProbe D q) =
            printedPreparedFibreFactor (2 * (d + 1)) *
              ∑ γ : Fin (2 * (d + 1)) → Fin 4, V d (preparedParentChargeProbe q γ) := by
  obtain ⟨ε₀, hε₀, H₀⟩ := printedPreparedReceivingRoots_incomingClasses_uniform D
  obtain ⟨κ, b, C, r, c₁, cΓ, hκ, hb, hC, hr, _, hc₁, hcΓ, hreserve, Hmass⟩ :=
    printedPreparedReceivingRoots_joinedMass_withPositiveShellControl D
  let lam := c₁ / cΓ
  let ε := min ε₀ (min r (1 / (1 + lam * C)))
  have hlam : 0 ≤ lam := div_nonneg hc₁.le hcΓ.le
  refine ⟨ε, lt_min hε₀ (lt_min hr (by positivity)), ?_⟩
  intro a w z η j hη hηε ha hw₀ hz₀ hw hz s R O V hV d q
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
  have hAbs := lowForm_sectorMass_bound O.term hκ.le (zero_lt_one.trans_le hb) ht hRaw
    (2 * d) (preparedParentCellProbe D q) (preparedParentCellProbe_summableFirst D (by omega) q)
  obtain ⟨child, hIn, _⟩ := H₀ D a w' z' η hη (hηε.trans (min_le_left _ _)) ha hw'₀ hz'₀ hw' hz' j
  have hZ (i : Fin (j + 2)) : 1 + (s i).2 ≠ 0 := by
    have hh := (abs_le.mp (hz i (by omega : i.val ≤ j + 1))).1
    change 1 + z i ≠ 0
    intro he
    linarith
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
    (fun i => hz i (by omega)) hZ hV.1 R Q S₀ rfl hres _ (by positivity) hsmall child hIn
    ((ENNReal.tsum_le_tsum fun _ => JetKernel.normAt_le_of_spatialWeight_le _
      S₀.scale_pos.le hκ.le).trans hMass) d q
  have hSum := printedTag_hasSum (printedPreparedOutputTree child)
    (fun i => (O.term i).lowForm (2 * d) (preparedParentCellProbe D q)) _ hAbs
    ((preparedParentSampledForestFibre_hasSum_of_step D a j s hZ
      (hlast.trans_lt (by norm_num)) V hV d q).mul_left _)
    hOut (fun hd => printedFreshOutput_lowForm_zero_of_degree_ne D j s hlast R child d hd q)
  refine ⟨hAbs, hSum, ?_⟩
  rw [JetKernel.lowForm_tsum_of_norms O.term hκ.le (zero_lt_one.trans_le hb) ht hRaw]
  · exact hSum.tsum_eq
  · exact preparedParentCellProbe_summableFirst D (by omega) q

end TiltedIsing.Impl.Reference.GMT17Printed
