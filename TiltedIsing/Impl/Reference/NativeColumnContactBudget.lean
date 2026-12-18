-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeColumnCenteredRows
public import TiltedIsing.Impl.Reference.NativeColumnCornerEstimate
import all TiltedIsing.Impl.Reference.NativeContactReadback
import Mathlib.Tactic

/-! # The six contact masses of a centred torus column -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem readoutColor (b : Bool) : decide ((if b then (1 : ℤˣ) else -1) = 1) = b := by
  cases b <;> decide

private theorem strictDiagonalSigns {v : ℤˣ} {p q : Bool}
    (h : nativePositionLocalColorIndex (decide (v = 1), !p) <
      nativePositionLocalColorIndex (decide (v = 1), !q)) : p = false ∧ q = true := by
  cases p <;> cases q <;> simp_all [nativePositionLocalColorIndex]

private theorem cornerCoordinates (n : ℤ × ℤ)
    (hn : n ∈ ({(0,0), (-1,0), (0,-1), (-1,-1)} : Finset (ℤ × ℤ))) :
    (n.1 = -1 ∨ n.1 = 0) ∧ (n.2 = -1 ∨ n.2 = 0) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl <;> simp

private theorem cornerPairDistinct
    (c L : ℝ) (n m : ℤ × ℤ) (hn : n ∈ irModes c L) (hm : m ∈ irModes c L)
    (v w : ℤˣ) (p q : Bool) (h : v ≠ w ∨ p ≠ q) :
    phiIdx (irEquiv c L (⟨n, hn⟩, v)) p ≠ phiIdx (irEquiv c L (⟨m, hm⟩, w)) q := by
  intro e
  obtain ⟨e₁, e₂⟩ := phiIdx_inj.mp e
  exact h.elim
    (fun hv => hv (congrArg Prod.snd ((irEquiv c L).injective e₁)))
    (fun hp => hp e₂)

private theorem nativeCornerSum_opposite_eq_zero
    {c L : ℝ} (hc : 0 < c) (hL : 0 < L) (w : ℤˣ) (Y : Alg (irDim c L))
    (hTurn : packet7C3QuarterTurnMap hc hL Y = (Complex.I * ((w : ℤ) : ℂ)) • Y) :
    ∑ n ∈ ({(0,0), (-1,0), (0,-1), (-1,-1)} : Finset (ℤ × ℤ)),
      twoPointKernel c L Y n (-w) = 0 := by
  have h := finiteLocalValues_nu_neg_eq_zero_of_quarterTurn hc hL w hTurn
  change (twoPointKernel c L Y (0,0) (-w) + twoPointKernel c L Y (-1,0) (-w) +
    twoPointKernel c L Y (0,-1) (-w) + twoPointKernel c L Y (-1,-1) (-w)) / 4 = 0 at h
  have h' := (div_eq_zero_iff.mp h).resolve_right (by norm_num)
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  linear_combination h'

/-- When the centred shell has the active lowest-mode coefficient zero
and obeys charge and quarter-turn symmetry, each strictly ordered local
amplitude costs at most twice the relative corner momentum times the
non-contact row mass in engineering units. -/
theorem nativeMarkedContact_atomMass_le_of_centeredRows
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (c L T : ℝ) [Fact (0 < T)] (hc : 0 < c) (hL : 0 < L) (a : ℂ) (ha : a ≠ 0)
    (j : ℕ) (w : ℤˣ) (Y : Alg (irDim c L))
    (Tm κ ρ s r η : ℝ) [Fact (0 < r*Tm)] (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hs : 0 < s) (hη : η ≤ 1) (hπ : Real.pi / T ≤ η*s)
    (U : NativePositionWords (nativePositionShellWordLabels labels nativePositionLocalWordLabels))
    [∀ l, IsFiniteMeasure (U 1 l).variation] (α : NativePositionLocalLabel 1 → ℂ)
    (hU : ∀ γ, U 1 (.contact γ) = VectorMeasure.dirac 0 (α γ))
    (hzero : ∀ γ, ¬ nativePositionLocalColorIndex (γ 0) < nativePositionLocalColorIndex (γ 1) → α γ = 0)
    (hcharge : nativeChargeMap c L Y = Y)
    (hTurn : packet7C3QuarterTurnMap hc hL Y = (Complex.I * ((w : ℤ) : ℂ)) • Y)
    (hcenter : twoPointKernel c L Y (0,0) w = 0) :
    let corners : Finset (ℤ × ℤ) := {(0,0), (-1,0), (0,-1), (-1,-1)}
    (∀ n ∈ corners, n ∈ irModes c L ∧ planeNorm (adaptedMode L n) ≤ c / 2^j) →
    let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
    let word (l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1) :=
      nativeSuccessorPairedJetWord c L T a (new.colors 1 l) (new.directions 1 l) (U 1 l)
    let Q := nativeReceivingLowModeProjection c L j
    (∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ, (∀ Z, read (Q Z) = read Z) →
      HasSum (fun l => read (word l)) (read (Q Y))) →
    ∀ β : NativePositionLocalLabel 1,
    nativePositionLocalColorIndex (β 0) < nativePositionLocalColorIndex (β 1) →
    ENNReal.ofReal (ρ^2) * ‖α β‖ₑ ≤ ENNReal.ofReal (2 * η) *
      nativeJetFamilyMass
        (fun l : {l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1 //
          ∀ γ : NativePositionLocalLabel 1, l ≠ .contact γ} => new.degree 1 l.val)
        Tm κ ρ s r (fun l => new.directions 1 l.val) (fun l => U 1 l.val) := by
  classical
  intro corners hmodes new word Q hrep β hβ
  let v₀ : ℤˣ := if (β 0).1 then 1 else -1
  let v₁ : ℤˣ := if (β 1).1 then 1 else -1
  let p := !(β 0).2
  let q := !(β 1).2
  have hb : ![(decide (v₀ = 1), !p), (decide (v₁ = 1), !q)] = β := by
    funext i
    fin_cases i
    · exact Prod.ext (readoutColor (β 0).1) (Bool.not_not _)
    · exact Prod.ext (readoutColor (β 1).1) (Bool.not_not _)
  let Noncontact := {l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1 //
    ∀ γ : NativePositionLocalLabel 1, l ≠ .contact γ}
  let M := nativeJetFamilyMass (fun l : Noncontact => new.degree 1 l.val)
    Tm κ ρ s r (fun l => new.directions 1 l.val) (fun l => U 1 l.val)
  let B := ENNReal.ofReal (2*(L/T)^2*‖a‖⁻¹^2/ρ^2*η) * M
  let K := a⁻¹^2 * ((L : ℂ)/T)^2
  let read (n m : ℤ × ℤ) (hn : n ∈ corners) (hm : m ∈ corners) :=
    nativeNeutralCornerContactRead c L n m (hmodes n hn).1 (hmodes m hm).1 v₀ v₁ p q
  have hread (n m : ℤ × ℤ) (hn : n ∈ corners) (hm : m ∈ corners)
      (hik : phiIdx (irEquiv c L (⟨n, (hmodes n hn).1⟩, v₀)) p ≠
        phiIdx (irEquiv c L (⟨m, (hmodes m hm).1⟩, v₁)) q)
      (hNeutral : ∀ z, (∏ l ∈ ({phiIdx (irEquiv c L (⟨n, (hmodes n hn).1⟩, v₀)) p,
        phiIdx (irEquiv c L (⟨m, (hmodes m hm).1⟩, v₁)) q} : Finset (Fin (4*irDim c L))),
        nativeCenteredRetainedTranslation c L T z l) = 1) :
      ‖read n m hn hm Y - α β * K‖ₑ ≤ B := by
    have hmask := nativeNeutralCornerContactRead_lowModeProjection c L j n m
      (hmodes n hn).1 (hmodes m hm).1 v₀ v₁ p q (hmodes n hn).2 (hmodes m hm).2
    have hsum := hrep (read n m hn hm) hmask
    rw [hmask Y] at hsum
    obtain ⟨hn₁, hn₂⟩ := cornerCoordinates n hn
    obtain ⟨hm₁, hm₂⟩ := cornerCoordinates m hm
    have hh := nativeNeutralCornerContactRead_error_le_of_rows labels c L T a n m
      (hmodes n hn).1 (hmodes m hm).1 hn₁ hn₂ hm₁ hm₂ v₀ v₁ p q
      Tm κ ρ s r η hκ hρ hs hη hπ hik hNeutral
    rw [hb] at hh
    exact hh hβ U α hU hzero Y hsum
  have hn₀ : ((0,0) : ℤ × ℤ) ∈ corners := by simp [corners]
  have hn₁ : ((-1,-1) : ℤ × ℤ) ∈ corners := by simp [corners]
  by_cases hv : v₀ = v₁
  · have horder : nativePositionLocalColorIndex (decide (v₀ = 1), !p) <
        nativePositionLocalColorIndex (decide (v₀ = 1), !q) := by
      have hstrict : nativePositionLocalColorIndex (decide (v₀ = 1), !p) <
          nativePositionLocalColorIndex (decide (v₁ = 1), !q) := by
        have h := (congrArg (fun γ : Fin 2 → Bool × Bool =>
          nativePositionLocalColorIndex (γ 0) < nativePositionLocalColorIndex (γ 1)) hb).mpr hβ
        exact h
      rwa [← hv] at hstrict
    have hsides := strictDiagonalSigns horder
    obtain ⟨hp, hq⟩ := hsides
    have hd (n : ℤ × ℤ) (hn : n ∈ corners) :
        ‖twoPointKernel c L Y n v₀ - α β * K‖ₑ ≤ B := by
      have hg : read n n hn hn Y = twoPointKernel c L Y n v₀ := by
        simpa only [read, ← hv, hp, hq] using
          nativeNeutralCornerContactRead_diagonal c L n (hmodes n hn).1 v₀ Y
      rw [← hg]
      apply hread n n hn hn
      · exact cornerPairDistinct c L n n _ _ v₀ v₁ p q (Or.inr (by simp [hp, hq]))
      · simpa only [hp, hq] using mixedPair_neutral c L T n (hmodes n hn).1 v₀ v₁
    by_cases hw : v₀ = w
    · apply nativeMarkedContact_atomMass_le_of_cornerRead hL (Fact.out : 0 < T) hρ ha
      simpa only [hw, hcenter, zero_sub, enorm_neg] using hd (0,0) hn₀
    · have hneg : v₀ = -w := by
        rcases Int.units_eq_one_or v₀ with h₀ | h₀ <;>
          rcases Int.units_eq_one_or w with h₁ | h₁ <;> simp_all
      exact nativeMarkedContact_atomMass_le_of_zero_sum_cornerReads corners ⟨_, hn₀⟩ hL
        (Fact.out : 0 < T) hρ ha (fun n => twoPointKernel c L Y n v₀)
        (by rw [hneg]; exact nativeCornerSum_opposite_eq_zero hc hL w Y hTurn) hd
  · by_cases hpq : p = q
    · have hik := cornerPairDistinct c L (0,0) (-1,-1) (hmodes _ hn₀).1
        (hmodes _ hn₁).1 v₀ v₁ p q (Or.inl hv)
      have h := hread (0,0) (-1,-1) hn₀ hn₁ hik (by
        rw [← hpq]
        exact sameSignOppositeModePair_neutral c L T _ _ _ _
          (by norm_num) (by norm_num) v₀ v₁ p (by simpa only [← hpq] using hik))
      have hz : read (0,0) (-1,-1) hn₀ hn₁ Y = 0 :=
        nativeNeutralCornerContactRead_eq_zero_of_charge _ _ _ _ hv p q hcharge
      exact nativeMarkedContact_atomMass_le_of_cornerRead hL (Fact.out : 0 < T) hρ ha
        (by simpa only [hz, zero_sub, enorm_neg] using h)
    · have hik := cornerPairDistinct c L (0,0) (0,0) (hmodes _ hn₀).1
        (hmodes _ hn₀).1 v₀ v₁ p q (Or.inl hv)
      have h := hread (0,0) (0,0) hn₀ hn₀ hik (by
        cases ep : p <;> cases eq : q
        · exact (hpq (ep.trans eq.symm)).elim
        · simpa only [ep, eq] using mixedPair_neutral c L T (0,0) (hmodes _ hn₀).1 v₀ v₁
        · simpa only [ep, eq, Finset.pair_comm] using
            mixedPair_neutral c L T (0,0) (hmodes _ hn₀).1 v₁ v₀
        · exact (hpq (ep.trans eq.symm)).elim)
      have hz : read (0,0) (0,0) hn₀ hn₀ Y = 0 :=
        nativeNeutralCornerContactRead_eq_zero_of_charge _ _ _ _ hv p q hcharge
      exact nativeMarkedContact_atomMass_le_of_cornerRead hL (Fact.out : 0 < T) hρ ha
        (by simpa only [hz, zero_sub, enorm_neg] using h)

end TiltedIsing.Impl.Reference.Packet7R1
