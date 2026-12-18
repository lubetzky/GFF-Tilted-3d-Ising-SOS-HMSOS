-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedBilinearJointMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorWorkingF54

/-! # Joint absolute tests of the translated remainder -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- The source-pinned incoming bilinear mass suffices for joint tests of the
actual trim, with arbitrary derivative labels. The spatial cap can be
chosen before the physical chart and shell. -/
theorem packet8RouteB_joint_trimmed_singleton_lowTest_of_bilinearMass :
    ∃ κ₀ > (0 : ℝ), ∀ (G : AdaptedInfraredCutoffData) {κ : ℝ}, 0 < κ → κ ≤ κ₀ →
      let D := physicalKernelChart G false
      ∀ (U : SourceWord → Raw), PhysicalT2SourceCovariant D.p U →
        ∀ (j : ℕ) (t : Fin 3),
        sourceBilinearMass κ (infraredScale (physicalNativeShellChart G).shell j)
          (bilinear (0,t) (U [(0,t)])) < ⊤ →
        ∀ (A : Pt → ℂ), (Summable fun z => ‖A z‖) →
        ∀ (ζ : ℂ) (R : ℝ), ∀ (a : Fin 2 → Fin 4) (m : Fin 2 → JetMultiIndex)
          (φ : JetLowFamily R 2),
        Summable (fun q : Pt × (Fin 2 → Pt) =>
          ‖A q.1 * sourceRGRawNormalize ζ
            (D.sourceR (j + 1) (q.1,t) (U [(q.1,t)]))
              2 (fun i => (a i,m i)) q.2 *
            ∏ i, φ.jetValue i (a i,m i) (q.2 i)‖) := by
  obtain ⟨κ₀, hκ₀, hF54⟩ := physicalT3_uniformF54_mass_finite_succ
  refine ⟨κ₀, hκ₀, ?_⟩
  intro G κ hκ hcap D U hCov j t hMass A hA ζ R a m φ
  let C := physicalNativeShellChart G
  let V : SourceWord → Raw := fun w =>
    match w with
    | [e] => D.sourceR (j + 1) e (U [e])
    | _ => fun _ _ _ => 0
  have hV : PhysicalT2SourceCovariant D.p V := by
    intro y w
    rcases w with _ | ⟨e, _ | ⟨f, fs⟩⟩
    · intro n l x
      exact (zero_mul _).symm
    · exact physicalT2_sourceR_translate D (j + 1) (hCov y [e])
    · intro n l x
      exact (zero_mul _).symm
  have hOrigin : bilinear (0,t) (V [(0,t)]) =
      sourceBilinearF54Remainder C (j + 1) (bilinear (0,t) (U [(0,t)])) := by
    exact D.sourceGraph C rfl rfl j (0,t) (U [(0,t)])
  have hOut : sourceBilinearMass κ (infraredScale C.shell (j + 1))
      (bilinear (0,t) (V [(0,t)])) < ⊤ := by
    rw [hOrigin]
    exact hF54 κ hκ hcap C Loc.taylor j _ hMass
  have hs : 0 < infraredScale C.shell (j + 1) :=
    div_pos C.shell.dStar.property (by positivity)
  have h := packet8RouteB_joint_singleton_lowTest_of_mass V hV t A hA hκ.le hs hOut a m φ
  refine (h.mul_left ‖ζ⁻¹‖).congr ?_
  intro q
  simp only [sourceRGRawNormalize, V, Nat.reduceDiv, pow_one, norm_mul]
  ring

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
