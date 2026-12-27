import Copositive.Paper10.CertificateDeformation

/-! Closed comparisons for the deformation, using only kernel reduction. -/

namespace Copositive.Paper10.Fourier

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

theorem normalized_check : normalization.model.within 0 1 1 1 = true := by decide +kernel

theorem real_check : Pair.saddle.re.model.within 29 100 41 100 = true := by decide +kernel

theorem imaginary_check :
    Pair.saddle.im.model.within (-1) 1000 (-1) (10^26) = true := by decide +kernel

theorem angular_check :
    Pair.angular.model.within (-1) 1000 (-1) (10^26) = true := by decide +kernel

end Copositive.Paper10.Fourier
