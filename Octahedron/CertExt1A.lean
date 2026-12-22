module

public import Octahedron.BernsteinTree
public import Octahedron.CertExt1Grids

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

@[expose] public section

namespace Octahedron

private theorem ext1Grid_19_wf_b : checkGridWF 30 15 ext1Grid_19 = true := rfl
private theorem ext1Grid_19_chk : checkBernTreeSphere 30 BIAS1 ((.rot (.splitE0 (.rot (.splitE0 (.leafPruned (49, 37, 14) 100) (.rot (.rot (.splitE0 .leafNeg .leafNeg))))) .leafNeg))) (20, 20, 8) (26, 14, 8) (24, 24, 0) 48 12 16 ext1Grid_19 = true := rfl
theorem ext1Grid_19_neg : BoxNegSphere 30 15 BIAS1 (20, 20, 8) (26, 14, 8) (24, 24, 0) 48 12 16 ext1Grid_19 :=
  checkBernTreeSphere_sound 30 15 BIAS1 _ (20, 20, 8) (26, 14, 8) (24, 24, 0) 48 12 16 ext1Grid_19 (by omega) (by omega) (checkGridWF_sound 30 15 _ ext1Grid_19_wf_b) ext1Grid_19_chk

private theorem ext1Grid_35_wf_b : checkGridWF 30 15 ext1Grid_35 = true := rfl
private theorem ext1Grid_35_chk : checkBernTreeSphere 30 BIAS1 ((.splitRad (.rot (.splitE0 (.leafPruned (67, 17, 17) 100) (.rot (.splitE0 .leafNeg .leafNeg)))) (.leafPruned (58, 33, 8) 100))) (16, 4, 4) (20, 2, 2) (12, 12, 0) 24 1 2 ext1Grid_35 = true := rfl
theorem ext1Grid_35_neg : BoxNegSphere 30 15 BIAS1 (16, 4, 4) (20, 2, 2) (12, 12, 0) 24 1 2 ext1Grid_35 :=
  checkBernTreeSphere_sound 30 15 BIAS1 _ (16, 4, 4) (20, 2, 2) (12, 12, 0) 24 1 2 ext1Grid_35 (by omega) (by omega) (checkGridWF_sound 30 15 _ ext1Grid_35_wf_b) ext1Grid_35_chk

theorem ext1Grid_7_wf_b : checkGridWF 30 15 ext1Grid_7 = true := rfl
theorem ext1Grid_7_eq : angSplitGridFast (rotGridNat 30 (rotGridNat 30 ext1Grid_7)) = (ext1Grid_9, ext1Grid_10) := rfl

theorem ext1Grid_8_wf_b : checkGridWF 30 15 ext1Grid_8 = true := rfl
theorem ext1Grid_8_eq : angSplitGridFast (rotGridNat 30 (rotGridNat 30 ext1Grid_8)) = (ext1Grid_13, ext1Grid_14) := rfl

theorem ext1Grid_24_wf_b : checkGridWF 30 15 ext1Grid_24 = true := rfl
theorem ext1Grid_24_eq : angSplitGridFast ext1Grid_24 = (ext1Grid_35, ext1Grid_36) := rfl

private theorem ext1Grid_20_wf_b : checkGridWF 30 15 ext1Grid_20 = true := rfl
private theorem ext1Grid_20_chk : checkBernTreeSphere 30 BIAS1 ((.leafPruned (54, 29, 17) 100)) (26, 14, 8) (32, 8, 8) (24, 24, 0) 48 12 16 ext1Grid_20 = true := rfl
theorem ext1Grid_20_neg : BoxNegSphere 30 15 BIAS1 (26, 14, 8) (32, 8, 8) (24, 24, 0) 48 12 16 ext1Grid_20 :=
  checkBernTreeSphere_sound 30 15 BIAS1 _ (26, 14, 8) (32, 8, 8) (24, 24, 0) 48 12 16 ext1Grid_20 (by omega) (by omega) (checkGridWF_sound 30 15 _ ext1Grid_20_wf_b) ext1Grid_20_chk

theorem ext1Grid_13_wf_b : checkGridWF 30 15 ext1Grid_13 = true := rfl
theorem ext1Grid_13_eq : radSplitGridNat ext1Grid_13 = (ext1Grid_15, ext1Grid_16) := rfl

private theorem ext1Grid_29_wf_b : checkGridWF 30 15 ext1Grid_29 = true := rfl
private theorem ext1Grid_29_chk : checkBernTreeSphere 30 BIAS1 (.leafNeg) (24, 0, 0) (18, 6, 0) (16, 4, 4) 24 0 8 ext1Grid_29 = true := rfl
theorem ext1Grid_29_neg : BoxNegSphere 30 15 BIAS1 (24, 0, 0) (18, 6, 0) (16, 4, 4) 24 0 8 ext1Grid_29 :=
  checkBernTreeSphere_sound 30 15 BIAS1 _ (24, 0, 0) (18, 6, 0) (16, 4, 4) 24 0 8 ext1Grid_29 (by omega) (by omega) (checkGridWF_sound 30 15 _ ext1Grid_29_wf_b) ext1Grid_29_chk

theorem ext1Grid_23_wf_b : checkGridWF 30 15 ext1Grid_23 = true := rfl
theorem ext1Grid_23_eq : radSplitGridNat ext1Grid_23 = (ext1Grid_25, ext1Grid_26) := rfl

end Octahedron
