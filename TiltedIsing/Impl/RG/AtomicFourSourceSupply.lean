-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.AtomicFourSourceFromMemberDiscs
public import TiltedIsing.Impl.RG.AtomicFourSourceFromMemberDiscsOn
public import TiltedIsing.Impl.RG.SchwartzTerminalCompact
public import TiltedIsing.Impl.Reference.SelectedReceivingVacua
import Mathlib.Tactic
import TiltedIsing.Impl.RG.UVCompactSmoothedPairBound

/-! # Four-source supply once the stopped selection meets the vacuum scale cap -/

public section

open Set TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.GMT17Printed
open TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51

private theorem atomicSmoothedPairBound (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) :
    Packet9UVCompactSmoothedPairBound K hpos := by
  let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hsmall : Real.sqrt 1000 * ε ≤ 1/64 := by
    dsimp [ε]
    rw [mul_inv_le_iff₀ (by positivity)]
    nlinarith only [Real.sqrt_nonneg 1000]
  exact packet9UV_compactSmoothedPairBound K hK hpos ε hε hsmall

/-- Supply the atomic four-source input using the quartic atom and the
receiving-vacuum scale cap chosen before the stopped member. -/
theorem packet8_atomicShellSupply_of_quartic_and_vacuumCap
    {hPrinted : GMT17Proposition10Input} (hRun : Packet10RemergeStoppedRun hPrinted)
    (hQuartic : Packet8AtomicSupply hRun (fun P => Packet8AtomicQuartic P))
    (hCap : ∀ F hF, let A := (packet10AtomicReference hRun F hF).hRun
      A.selection.s.val ≤ (selectedNativeReceivingVacua_of_proposition10
        A.support.val A.support.property hPrinted).choose) :
    Packet8AtomicSupply hRun (fun P => Packet8AtomicRadius (Packet8AtomicShell P)) := by
  intro F hF
  dsimp only
  intro _ _
  let P := packet10AtomicReference hRun F hF
  let A := P.hRun
  obtain ⟨Rv, hRv, H⟩ := (selectedNativeReceivingVacua_of_proposition10
    A.support.val A.support.property hPrinted).choose_spec.2 A.selection.P (hCap F hF)
  exact packet8_atomicShell_of_quartic_and_memberDiscs P
    (packet8AtomicSupply_at hQuartic F hF) ⟨Rv, hRv, fun i => (H i).2⟩
    (atomicSmoothedPairBound _ isCompact_Icc _)

/-- Supply the compact-slope atomic clause on its fixed reference, with
the same quartic and receiving-vacuum inputs. -/
theorem packet8_atomicShell_of_quartic_and_vacuumCapOn
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (hPrinted : GMT17Proposition10Input) (hQuartic : Packet8AtomicQuarticOn P)
    (hCap : P.hRun.selection.s.val ≤ (selectedNativeReceivingVacua_of_proposition10
      P.hRun.support.val P.hRun.support.property hPrinted).choose) :
    Packet8AtomicRadius (Packet8AtomicShellOn P) := by
  let A := P.hRun
  obtain ⟨Rv, hRv, H⟩ := (selectedNativeReceivingVacua_of_proposition10
    A.support.val A.support.property hPrinted).choose_spec.2 A.selection.P hCap
  exact packet8_atomicShell_of_quartic_and_memberDiscsOn P hQuartic
    ⟨Rv, hRv, fun i => (H i).2⟩ (atomicSmoothedPairBound _ isCompact_Icc _)

end TiltedIsing.Impl.RG.Weak51
