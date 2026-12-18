-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedPairRelativeRoots

/-! # Absolute outgoing pair roots from the three incoming source sectors -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- Only orders zero, one and two are used by an outgoing pair. At a
fixed shell, the marked masses are finite and can be absorbed by choosing
a common source weight after reserving the ordinary smallness margin. -/
theorem packet8RouteB_orderedPair_relativeRoots_of_smallOrdinary
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {κ s Ci Cg Cp ρ x : ℝ}
    (G : SourceMergerRowBounds (sourceRGRescaledPairing g s) κ s Ci Cg Cp)
    (hκ : 0 ≤ κ) (hCi : 0 ≤ Ci) (hCg : 0 < Cg) (hρ : 0 < ρ)
    (hτ : Real.sqrt Cg / ρ ≤ 1 / 8) (hsmall : 2 * (Ci / Cg) * x < 1)
    (U : SourceWord → Raw) (hCov : PhysicalT2SourceCovariant p U)
    (hSector : ∀ {m : ℕ}, m ≤ 2 → ∀ (typ : Fin m → Fin 3),
      Summable (correctionSectorRow U typ κ ρ s))
    (hOrd : (∑' z, correctionSectorRow U (Fin.elim0 : Fin 0 → Fin 3) κ ρ s z) < x)
    (c : Fin 2 → Fin 3) (k : ℕ) (a : Fin (k + 2) → JetLeg) :
    Summable (fun z : Pt × (OrderedFieldRoot × (Fin (k + 2) → Pt)) =>
      ‖orderedFieldRoot g U [(0,c 0),(z.1,c 1)] z.2.1 (k + 2) a z.2.2‖) := by
  classical
  let V (w : SourceWord) : Raw := if w.length ≤ 2 then U w else fun _ _ _ => 0
  have hAgree (w : SourceWord) (hw : w.length ≤ 2) : V w = U w := if_pos hw
  have hTranslate : PhysicalT2SourceCovariant p V := by
    intro v w n a z
    by_cases h : w.length ≤ 2
    · simpa only [V, List.length_map, if_pos h] using hCov v w n a z
    · simp only [SourceRGRawTranslates, V, List.length_map, if_neg h, zero_mul]
  have hRow {m : ℕ} (typ : Fin m → Fin 3) (z : Σ n, CorrectionPositiveWord n m) :
      correctionSectorRow V typ κ ρ s z =
        if m ≤ 2 then correctionSectorRow U typ κ ρ s z else 0 := by
    by_cases h : m ≤ 2 <;>
      simp only [correctionSectorRow, correctionRelativeSourceMass, V, List.length_ofFn, h,
        ite_true, ite_false, norm_zero, mul_zero]
  have hAll {m : ℕ} (typ : Fin m → Fin 3) : Summable (correctionSectorRow V typ κ ρ s) := by
    by_cases hm : m ≤ 2
    · exact (hSector hm typ).congr (fun z => by rw [hRow, if_pos hm])
    · exact summable_zero.congr (fun z => by rw [hRow, if_neg hm])
  let I := Σ m : Fin 3, Fin m.val → Fin 3
  let mass (i : I) : ℝ := ∑' z, correctionSectorRow U i.2 κ ρ s z
  let C : ℝ := ∑ i : I, mass i
  have hNonneg (i : I) : 0 ≤ mass i := by
    apply tsum_nonneg
    intro z
    unfold correctionSectorRow correctionRelativeSourceMass correctionRetainedWordWeight
    positivity [G.scale_pos]
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => hNonneg i
  have hMass {m : ℕ} (_ : 0 < m) (typ : Fin m → Fin 3) :
      (∑' z, correctionSectorRow V typ κ ρ s z) ≤ C * (1 : ℝ)^m := by
    simp only [one_pow, mul_one, hRow]
    by_cases hm : m ≤ 2
    · simp only [if_pos hm]
      exact Finset.single_le_sum (fun i _ => hNonneg i)
        (Finset.mem_univ (⟨⟨m, by omega⟩,typ⟩ : I))
    · simpa only [if_neg hm, tsum_zero] using hC
  let q := ∑' z, correctionSectorRow U (Fin.elim0 : Fin 0 → Fin 3) κ ρ s z
  have hOrdV : (∑' z, correctionSectorRow V (Fin.elim0 : Fin 0 → Fin 3) κ ρ s z) ≤ q := by
    simp only [q, hRow, Nat.zero_le, ite_true, le_refl]
  obtain ⟨ht, _, A, hA, hAs, hAx, hInput⟩ := allWord_inputReserve_of_sectorMass V κ hρ
    G.scale_pos hOrd hC one_pos hAll hOrdV hMass
  have hRoots := packet8RouteB_orderedPair_relativeRoots_of_inputReserve G hκ hCi hCg hρ hτ ht
    hsmall A hA hAs hAx V hTranslate hAll hInput c k a
  apply hRoots.congr
  rintro ⟨v,i,z⟩
  let word : SourceWord := [(0,c 0),(v,c 1)]
  have hw : word.length ≤ 2 := by simp [word]
  change ‖orderedFieldRoot g V word i (k + 2) a z‖ = ‖orderedFieldRoot g U word i (k + 2) a z‖
  rcases i with _ | (d | ⟨l,d⟩)
  · simp only [orderedFieldRoot, hAgree word hw]
  · simp only [orderedFieldRoot, hAgree word hw]
  · have hAlloc (R : (Fin (l + 2) → Raw) → ℂ) : allocate word V R = allocate word U R := by
      unfold allocate
      apply congrArg (fun u : ℂ => (word.length.factorial : ℂ)⁻¹ * u)
      apply Finset.sum_congr rfl
      intro owner _
      have hChildren (j : Fin (l + 2)) :
          V (subword word owner j) = U (subword word owner j) := by
        apply hAgree
        unfold subword
        exact (List.length_filterMap_le _ _).trans (List.length_ofFn.trans_le hw)
      rw [show (fun j => V (subword word owner j)) = _ from funext hChildren]
    simp only [orderedFieldRoot, hAlloc]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
