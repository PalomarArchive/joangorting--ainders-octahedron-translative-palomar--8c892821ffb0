module

public import Octahedron.BernsteinTree
public import Octahedron.CertExt1Grids

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

@[expose] public section

namespace Octahedron

private theorem ext1Grid_5_wf_b : checkGridWF 30 15 ext1Grid_5 = true := rfl
private theorem ext1Grid_5_chk : checkBernTreeSphere 30 BIAS1 ((.splitRad .leafNeg (.rot (.rot (.splitE0 .leafNeg (.splitRad .leafNeg (.splitRad .leafNeg .leafNeg))))))) (12, 12, 0) (10, 10, 4) (16, 4, 4) 24 0 2 ext1Grid_5 = true := rfl
theorem ext1Grid_5_neg : BoxNegSphere 30 15 BIAS1 (12, 12, 0) (10, 10, 4) (16, 4, 4) 24 0 2 ext1Grid_5 :=
  checkBernTreeSphere_sound 30 15 BIAS1 _ (12, 12, 0) (10, 10, 4) (16, 4, 4) 24 0 2 ext1Grid_5 (by omega) (by omega) (checkGridWF_sound 30 15 _ ext1Grid_5_wf_b) ext1Grid_5_chk

private theorem ext1Grid_32_wf_b : checkGridWF 30 15 ext1Grid_32 = true := rfl
private theorem ext1Grid_32_chk : checkBernTreeSphere 30 BIAS1 ((.rot (.splitE0 (.splitRad .leafNeg (.rot (.rot (.splitE0 .leafNeg (.leafPruned (88, 12, 0) 100))))) .leafNeg))) (40, 4, 4) (48, 0, 0) (36, 12, 0) 48 1 8 ext1Grid_32 = true := rfl
theorem ext1Grid_32_neg : BoxNegSphere 30 15 BIAS1 (40, 4, 4) (48, 0, 0) (36, 12, 0) 48 1 8 ext1Grid_32 :=
  checkBernTreeSphere_sound 30 15 BIAS1 _ (40, 4, 4) (48, 0, 0) (36, 12, 0) 48 1 8 ext1Grid_32 (by omega) (by omega) (checkGridWF_sound 30 15 _ ext1Grid_32_wf_b) ext1Grid_32_chk

private theorem ext1Grid_10_wf_b : checkGridWF 30 15 ext1Grid_10 = true := rfl
private theorem ext1Grid_10_chk : checkBernTreeSphere 30 BIAS1 ((.splitRad .leafNeg (.rot (.splitE0 .leafNeg .leafNeg)))) (10, 10, 4) (8, 8, 8) (16, 4, 4) 24 2 4 ext1Grid_10 = true := rfl
theorem ext1Grid_10_neg : BoxNegSphere 30 15 BIAS1 (10, 10, 4) (8, 8, 8) (16, 4, 4) 24 2 4 ext1Grid_10 :=
  checkBernTreeSphere_sound 30 15 BIAS1 _ (10, 10, 4) (8, 8, 8) (16, 4, 4) 24 2 4 ext1Grid_10 (by omega) (by omega) (checkGridWF_sound 30 15 _ ext1Grid_10_wf_b) ext1Grid_10_chk

theorem ext1Grid_30_wf_b : checkGridWF 30 15 ext1Grid_30 = true := rfl
theorem ext1Grid_30_eq : angSplitGridFast (rotGridNat 30 (rotGridNat 30 ext1Grid_30)) = (ext1Grid_31, ext1Grid_32) := rfl

theorem ext1Grid_0_wf_b : checkGridWF 30 15 ext1Grid_0 = true := rfl
theorem ext1Grid_0_eq : angSplitGridFast (rotGridNat 30 (rotGridNat 30 ext1Grid_0)) = (ext1Grid_1, ext1Grid_2) := rfl

private theorem ext1Grid_18_wf_b : checkGridWF 30 15 ext1Grid_18 = true := rfl
private theorem ext1Grid_18_chk : checkBernTreeSphere 30 BIAS1 ((.leafPruned (42, 42, 17) 100)) (12, 12, 0) (10, 10, 4) (16, 4, 4) 24 13 16 ext1Grid_18 = true := rfl
theorem ext1Grid_18_neg : BoxNegSphere 30 15 BIAS1 (12, 12, 0) (10, 10, 4) (16, 4, 4) 24 13 16 ext1Grid_18 :=
  checkBernTreeSphere_sound 30 15 BIAS1 _ (12, 12, 0) (10, 10, 4) (16, 4, 4) 24 13 16 ext1Grid_18 (by omega) (by omega) (checkGridWF_sound 30 15 _ ext1Grid_18_wf_b) ext1Grid_18_chk

private theorem ext1Grid_21_wf_b : checkGridWF 30 15 ext1Grid_21 = true := rfl
private theorem ext1Grid_21_chk : checkBernTreeSphere 30 BIAS1 (.leafNeg) (16, 16, 16) (24, 12, 12) (20, 20, 8) 48 3 4 ext1Grid_21 = true := rfl
theorem ext1Grid_21_neg : BoxNegSphere 30 15 BIAS1 (16, 16, 16) (24, 12, 12) (20, 20, 8) 48 3 4 ext1Grid_21 :=
  checkBernTreeSphere_sound 30 15 BIAS1 _ (16, 16, 16) (24, 12, 12) (20, 20, 8) 48 3 4 ext1Grid_21 (by omega) (by omega) (checkGridWF_sound 30 15 _ ext1Grid_21_wf_b) ext1Grid_21_chk

private theorem ext1Grid_31_wf_b : checkGridWF 30 15 ext1Grid_31 = true := rfl
private theorem ext1Grid_31_chk : checkBernTreeSphere 30 BIAS1 (.leafNeg) (32, 8, 8) (40, 4, 4) (36, 12, 0) 48 1 8 ext1Grid_31 = true := rfl
theorem ext1Grid_31_neg : BoxNegSphere 30 15 BIAS1 (32, 8, 8) (40, 4, 4) (36, 12, 0) 48 1 8 ext1Grid_31 :=
  checkBernTreeSphere_sound 30 15 BIAS1 _ (32, 8, 8) (40, 4, 4) (36, 12, 0) 48 1 8 ext1Grid_31 (by omega) (by omega) (checkGridWF_sound 30 15 _ ext1Grid_31_wf_b) ext1Grid_31_chk

private theorem ext1Grid_36_wf_b : checkGridWF 30 15 ext1Grid_36 = true := rfl
private theorem ext1Grid_36_chk : checkBernTreeSphere 30 BIAS1 ((.leafPruned (55, 44, 1) 100)) (20, 2, 2) (24, 0, 0) (12, 12, 0) 24 1 2 ext1Grid_36 = true := rfl
theorem ext1Grid_36_neg : BoxNegSphere 30 15 BIAS1 (20, 2, 2) (24, 0, 0) (12, 12, 0) 24 1 2 ext1Grid_36 :=
  checkBernTreeSphere_sound 30 15 BIAS1 _ (20, 2, 2) (24, 0, 0) (12, 12, 0) 24 1 2 ext1Grid_36 (by omega) (by omega) (checkGridWF_sound 30 15 _ ext1Grid_36_wf_b) ext1Grid_36_chk

end Octahedron
