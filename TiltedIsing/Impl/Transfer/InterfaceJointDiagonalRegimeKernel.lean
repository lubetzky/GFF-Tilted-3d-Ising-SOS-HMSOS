-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceJointDiagonalRestrictedAssembly
public import TiltedIsing.Impl.Interface.InterfaceKernelLawBridgeLift
import TiltedIsing.Impl.Transfer.InterfaceJointDiagonalWindow

/-! # The same physical regime kernel in the annealed and planar bounds -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory ProbabilityTheory Filter
open TiltedIsing.Impl TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical InterfaceDiscreteMeasurable

/--
Statement (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).
At each fixed good window choose the margin and period threshold from the
eligible-patch comparison at a common positive slope lower bound. Along
the actual winding sequence the physical tiling realizes every patch in
the regime eventually. The finite selector reads its restricted site law,
and the planar selector agrees at the same patch. Only eligible periods
and slopes are compared.
-/
theorem interfaceJointDiagonalRestrictedKernelInputs_of_regime {C₀ : ℕ}
    (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ (c : ℝ), 0 < c → c ≤ 1 →
      ∃ (n₀ margin : ℕ → ℕ), ∀ (θ₁ θ₂ : ℝ) (Θ : ℕ+ → ℕ+ × ℕ+),
      (∀ᶠ n : ℕ in atTop, c * (n.succPNat : ℝ) ≤ (Θ n.succPNat).1 ∧
        c * (n.succPNat : ℝ) ≤ (Θ n.succPNat).2) →
      InterfaceJointDiagonalRestrictedKernelInputs U β θ₁ θ₂ Θ margin
        interfaceKernelLawRootedGood
        (fun A r => interfaceKernelLawRegimeKernel U β c (margin r) (n₀ r) none A r)
        (fun n A r => interfaceKernelLawRegimeKernel U β c (margin r) (n₀ r) (some n.succ) A r) := by
  obtain ⟨β₁, hcompare⟩ := interfaceKernelLawRealizationLaw_eq_of_margin U
  obtain ⟨β₂, hfinite⟩ := interfacePerturbedKernelSummability U
  obtain ⟨β₃, hbase⟩ := interfaceJointLaw_baseMarginal_largeBeta U
  let β₀ := max β₁ (max β₂ β₃)
  refine ⟨β₀, fun β hβ c hc hc1 => ?_⟩
  have ⟨hβ₁, hβ₂, hβ₃⟩ : β₁ ≤ β ∧ β₂ ≤ β ∧ β₃ ≤ β := by
    simpa only [β₀, max_le_iff] using hβ
  choose n₀ margin hmatch using hcompare β hβ₁ c hc hc1
  let kernel (A : Finset (ℤ × ℤ)) (r : ℕ) (period : Option ℕ) :=
    interfaceKernelLawRegimeKernel U β c (margin r) (n₀ r) period A r
  refine ⟨n₀, margin, fun θ₁ θ₂ Θ hslopes => ?_⟩
  have hphysical (A : Finset (ℤ × ℤ)) (r : ℕ) (hg : interfaceKernelLawRootedGood A r) :
      ∀ᶠ n : ℕ in atTop, ∀ (hn : 3 ≤ (n.succPNat : ℕ))
        (M : RootingVolumeTorusTiling n.succPNat (Θ n.succPNat).1 (Θ n.succPNat).2),
        let m := n.succPNat
        let b := (interfaceKernelLawPatch (margin r) A r).restrict (interfaceJointBaseField M)
        let enl := interfaceWitnessEnlargement U β M
        let T := A.image (fun x => quotientHex (diagonalLattice m (Θ m).1 (Θ m).2) (blackVertex x))
        let restricted :=
          (interfaceRestrictedMeasure U β hn M enl (flatTorusProjection m (Θ m).1 (Θ m).2 0) r T).map
            (fun G => interfaceKernelLawPhysicalSites enl G A)
        kernel A r (some n.succ) b = restricted ∧ kernel A r none b = restricted := by
    have hceil : ⌈3 * (r : ℝ)⌉ = 3 * (r : ℤ) := by
      exact_mod_cast Int.ceil_intCast (3 * (r : ℤ))
    filter_upwards [hslopes, eventually_ge_atTop (n₀ r), eventually_ge_atTop (6 * r + 11)]
      with n hsl hn₀ hnB hn M
    have hsmall : 2 * (⌈3 * (r : ℝ)⌉ + 5) < (n.succPNat : ℤ) := by
      rw [hceil]
      change _ < ((n + 1 : ℕ) : ℤ)
      omega
    let b := (interfaceKernelLawPatch (margin r) A r).restrict (interfaceJointBaseField M)
    let q : InterfaceKernelLawRealization U β (margin r) A r b :=
      ⟨n.succPNat, (Θ n.succPNat).1, (Θ n.succPNat).2, hn, M, rfl,
        interfaceKernelLaw_observation_bound_of_good A r hg.1, hsmall, by
          apply hfinite β hβ₂ hn M.1 M.2
          intro p hp
          simpa [interfacePositiveBudgetReferencePatch] using (Finset.mem_filter.mp hp).1⟩
    have hq : n₀ r ≤ (q.n : ℕ) := hn₀.trans (Nat.le_succ _)
    have hselector (period : Option ℕ) (hqper : ∀ k, period = some k → (q.n : ℕ) = k) :
        kernel A r period b = (interfaceKernelLawRealizationLaw q).toMeasure := by
      have h : ∃ q' : InterfaceKernelLawRealization U β (margin r) A r b,
          InterfaceKernelLawRegime c (n₀ r) period q' := ⟨q, hq, hsl.1, hsl.2, hqper⟩
      change (if hw : ∃ q' : InterfaceKernelLawRealization U β (margin r) A r b,
          InterfaceKernelLawRegime c (n₀ r) period q'
        then (interfaceKernelLawRealizationLaw hw.choose).toMeasure
        else Measure.dirac (fun _ => some ∅)) = _
      rw [dite_eq_left h, hmatch r h.choose q h.choose_spec.1 hq h.choose_spec.2.1
        h.choose_spec.2.2.1 hsl.1 hsl.2 le_rfl hg]
    exact ⟨(hselector _ (fun k hk => (Option.some.inj hk))).trans
      (interfaceJointWindowRealizationLaw_toMeasure q),
      (hselector none (by intro k hk; cases hk)).trans
        (interfaceJointWindowRealizationLaw_toMeasure q)⟩
  refine ⟨interfaceKernelLawRootedGood_eventually, fun _ _ hg => hg.1,
    fun A r => interfaceKernelLawRegimeKernel_isMarkovKernel U β c (margin r) (n₀ r) none A r,
    fun n A r => interfaceKernelLawRegimeKernel_isMarkovKernel U β c (margin r) (n₀ r) (some n.succ) A r,
    ?_, ?_, fun A r _ => interfaceKernelLawRegimeKernel_planar U β c (margin r) (n₀ r) none A r⟩
  · intro A r hg
    filter_upwards [hphysical A r hg] with n hn hn3 M
    exact (hn hn3 M).1
  · intro A r hg
    filter_upwards [hphysical A r hg, eventually_ge_atTop (2 : ℕ)] with n hM hn
    have hn3 : 3 ≤ (n.succPNat : ℕ) := by
      change 3 ≤ n + 1
      omega
    let P : Measure InterfaceJointLimitConfiguration := interfaceJointLaw U β θ₁ θ₂ Θ n.succPNat
    let B := interfaceKernelLawPatch (margin r) A r
    let E : Set (B → InterfaceKernelLawV) := {b | kernel A r (some n.succ) b = kernel A r none b}
    have hE : MeasurableSet E := (Set.to_countable E).measurableSet
    let read : ((ℤ × ℤ) → InterfaceKernelLawV) → B → InterfaceKernelLawV := B.restrict
    have hread : Measurable read := Finset.measurable_restrict B
    change ∀ᵐ p ∂P, read p.2 ∈ E
    refine ae_of_ae_map (μ := P) (f := Prod.snd) (p := fun φ => read φ ∈ E)
      measurable_snd.aemeasurable ?_
    rw [show P.map Prod.snd = _ from hbase β hβ₃ θ₁ θ₂ Θ n.succPNat hn3]
    apply (ae_map_iff measurable_from_top.aemeasurable (hread hE)).2
    exact Eventually.of_forall fun M => (hM hn3 M).1.trans (hM hn3 M).2.symm

end TiltedIsing.Impl.Transfer
