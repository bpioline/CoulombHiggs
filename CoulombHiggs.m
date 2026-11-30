(* ::Package:: *)

(*********************************************************************
 *
 *  CoulombHiggs.m 7.2           
 *                                                          
 *  Copyright B. Pioline, November 2026
 *
 *  Distributed under the terms of the GNU General Public License 
 *
 * Release notes for 2.0: 
 * - Removed argument y from CoulombBranchFormula, CoulombBranchFormulaFromH, 
 *   HiggsBranchFormula
 * - New recursion scheme for computing CoulombF, old one can be used by setting 
 *   $QuiverRecursion=1
 * - CoulombBranchFormula now computes the Dolbeault polynomial, as a function of the 
 *   single centered degeneracies OmS[gam,y,t]; This is done by using SwapFugacity in 
 *   the last step. The y argument is dropped by using DropFugacity.
 * - The assumption that basis vectors have OmS=1 (and multiples thereof have OmS=0) can
 *   be relaxed by setting $QuiverOmSbasis=0; 
 * - New routines MutateRight, MutateRightOmS, OmSToOmS2, etc for mutations have been introduced. Generalized mutations are 
 *   by setting $QuiverMutationMult>1
 * - CyclicQuiverOmS[Avec_,t_] computes the single-centered invariant associated to a 
 *   cyclic Abelian quiver with arrows Mat[i,i+1]=Avec[i]
 * - GrassmannianPoincare[k,n,y] gives the Poincare polynomial of the Grassmannian G(k,n)
 *
 * Release notes for 2.1: 
 * - Optimized CoulombF, CoulombG; old procedure can be recovered by setting $QuiverOpt=False.
 * - Relaxed condition that FI parameters sum up to zero
 *
 * Release notes for 2.2:
 * - Introduced StackInvariantGen, relaxing antisymmetry of DSZ matrix 
 * - Introduced EulerForm, SubVectors
 * - Introduced StackInvariantFast, computing StackInvariantGen using Reineke's fast algorithm
 * - Introduced HuaFormula
 *
 * Release notes for 3.0:
 * - Fixed bug in HuaFormula
 * - Introduced JKIndex, etc
 *
 * Release notes for 3.1:
 * - Introduced elliptic genus computation 
 * - beware, the intersection points on torus have not been implemented yet - see JeffreyKirwan8
 *
 * Release notes for 4.2:
 * - Introduced Tree Flow Formula
 *
 * Release notes for 4.3:
 * - Fixed bug in CompleteChargeMatrix, 
 * - added CompleteChargeNumMatrix, PartialChargeNumMatrix
 * - added DisplayFlagList, DisplaySingList, FindDegrees, FindStableDomains
 * - fixed bug in determining relevant flags from Euler index
 *
 * Release notes for 4.4:
 * - optimized the enumeration of stable flags
 * - removed JKIndex**SplitFromStableFlags, JKIndex**FromStableFlags, TestStableFlag
 *
 * Release notes for 4.5:
 * - Introduced SplitNodes argument in JKIndexSplit
 * - Introduced $QuiverNoVM, $QuiverTrig, JKListuDisplay, 
 * - Optimized ZRational, ZRationalPartial
 * - externalized JKInitialize from JKIndex, JKIndexSplit
 * - Allowed chemical potentials via R-charge Matrix
 * - replaced ZRational,ResidueRat by ZTrig, ResidueTrig in JKIndex, JKIndexSplit
 * - Added DisplayFlagTree, AbelianSubQuiver, FlavoredRMatrix
 * - Updated SubDSZ
 * - Fixed CyclicQuiverOmS, AttractorFI, ListLoopRCharges
 * - Optimized ExpandTheta
 *
 * Release notes for 5.0:
 * - Removed z variable in hyperplanes
 * - Renamed gEuler, gRat, gTrig, etc into ZEuler, ZRational, ZTrig
 * - Renamed IndEuler, IndHirzebruch into JKEuler, JKChiGenus
 * - Renamed ListRelevantStableFlags into JKRelevantStableFlags 
 * - Renamed InitializeJK into JKInitialize
 * - Renamed global variables ChargeMatrix, Etavec into JKChargeMatrix, JKEta
 * - Renamed Frozen* into JKFrozen*, Listu into Listu*, FlagVertex* into JKVertex*
 * - Renamed ListAll* into JKListAll*, EXCEPT ListAllPartitions
 * - Renamed JKResidueRat into JKResidueRational
 * - Added Joyce-Song formula
 *
 * Release notes for 5.1:
 * - Added Mutate
 * - Added $QuiverOnlyMultipleBasisVector, TestMultipleBasisVector
 * - Updated ListAllPartitions
 * - Optimized PlaneTreeSign
 * - Renamed $QuiverOpt to $QuiverCoulombOpt, added $QuiverFlowTreeOpt
 * - Added FlowTreeFormulaRat, BinarySplits, ToPrimitive,
 * - Added NonAbelianFlowTreeFormula, ListFirstWalls
 * - Added EvalReinekeIndex, ReinekeIndex
 * - Added EvalCoulombIndexAtt, MinimalModifFast, ReduceDSZMatrix, CompareDSZMatrices
 * - Fixed bug in FindSingularities, which occurred when ChargeMatrix is empty
 * - Changed RMat \[Rule] PMat in SubDSZ
 *
 * Release notes for 5.2:
 * - Redirected AbelianStackInvariant to StackInvariant
 * - Renamed JoyceSongFormula into JoyceFormula
 * - Renamed SubCvecABelian into SubFIAbelian, RandomCvec into RandomFI
 * - Added AttractorTreeFormula and related routines
 * - Added NCDTSeriesFromCrystal and routines
 * - Added CyclicQuiverDSZ, HiggsedDSZ, ConnectedQuiverQ
 * - Modified OmbToHiggsG and HiggsGToOmb to allow arbitrary stability
 * - Added GaugeMotive, DTSpectrumFromOmAtt, TrivialStackInvariant
 * - Added ListPerfectMatchings, ListKnownBraneTilings, PlotToricFan, PlotQuiver
 * - Added HeightMatrixToDSZ, HeightMatrixFromPotential
 *
 * Release notes for 6.0:
 * - Added QuiverMultiplierMat, $QuiverMultiplierAssumption
 * 
 * Release notes for 6.1:
 * - Added TreeIndexOpt
 * - Removed PMat argument from TreeIndex
 * - Added D6Framing, D4Framing, CohomologicalWeight, CohomologicalSign, UnrefinedSeriesFromCrystal
 * - Merged ChargeFunction and VacuumChargeFunction
 * - Added data for Y30, Y31 
 * - Nmin and Nmax in NCDTSeriesFromOmAtt/OmS are now dimension vectors
 * - Added CyclicQuiverOmAtt,CyclicQuiverOmAttUnrefined,CyclicQuiverTrivialStacky 
 * - Added RefinedDerangementIndex
 *
 * Release notes for 6.2:
 * - Added ExtendedCoulombIndex, CoulombIndexResidue, FindCollinearSolutions
 * - Added ListClusters,  CoulombBranchFormulaNum,  CoulombBranchResidue
 * - Fixed gLR in TreeIndexOpt such that it does not include QuiverMultiplierMat
 * - Fixed FlowTreeFormula, added argument y to FlowTreeFormulaRat
 * - Added TropicalVertex
 *
 * Release notes for 7.0:
 * - Added DisplayArrowMatrix, WeightScalarProduct, GeneralWeight
 * - Added PerfectMatchingWeight, ShortestCycleWeight, SideWeight
 * - Added DualFan, InternalSidePoints, ExternalPoints, DimensionVectors
 * - Added D4FramedNCDTSeries, D4FramingDictionary, D6FramedNCDTSeries
 * - Fixed ListPerfectMatchings, HeightMatrixFromPotential, AddToCrystal
 * - Adjusted D4Framing, PlotTiling3D to match expected behaviour
 * - Angle arguments can now be replaced by a weight argument in NCDTSeriesFromCrystal
 * - Replaced the angle argument by a weight argument in CrystalWeight and DirectedSign
 * - Potential terms Wp and Wm are now non-commutative
 * - Added various safeguards and error messages for quiver routines 
 *
 * Release notes for 7.1:
 * - Fixed FlowTreeFormula, FlowTreeFormulaRat
 * - Added ChargeMatrixFromToricQuiver, JKToricInitialize, UpdateJKList
 * - Adjusted JKIndex to simplify expressions
 * - Added ZEulerFromQuiver, ZRatFromQuiver, ZEllipticFromQuiver, FlagResidue
 * - Added AddAtomToCrystal, EtaVectorFromEtas, CanonicalPartitionForm
 * - JKResidueFromCrystals, JKResidueFromNode, JKResidueAtSingularity
 * - Added FramedHeightMatrix, FramedJKResidue, D6FramedJKResidue, D4FramedJKResidue
 * 
 * Release notes for 7.2:
 * - Added ThetaDerivativeAtZero, JKPotentialDegree, LinearToMultiplicativeWeight
 * - Added SeriesFromInvariants, JKInvariantsFromNode, ChiYFromJKResidue
 * - Added JKLinearIntegrandData, JKStableFlagsFromBlocks, 
 * - Added JKResidueFromBlocks, JKGenericResidueFromBlocks, JKEllipticResidueFromBlocks
 * - Adjusted FramedJKResidue, D6FramedJKResidue, D4FramedJKResidue
 * - Adjusted JKResidueFromCrystals, JKResidueFromNode, JKResidueAtSingularity
 * - Fixed D4FramedNCDTSeries, ExpandTheta
 * - Normalized DualFan, Optimized ListPerfectMatchings
 * - Removed AddAtomToCrystal
 *********************************************************************)
Print["CoulombHiggs 7.2 - A package for evaluating quiver invariants"];


BeginPackage["IndexVars`"];
Protect[tau, y];
EndPackage[];

BeginPackage["CoulombHiggs`"]
Needs["IndexVars`"]

Unprotect[CoulombF, CoulombG]; (* avoid name conflict with new functions in Mathematica 13 *)
ClearAll[CoulombF, CoulombG];



(** symbols **)

y::usage = "Angular momentum fugacity, conjugate to sum of Dolbeault degrees";

z::usage = "Angular momentum chemical potential, y=Exp[I Pi z]";

t::usage = "fugacity, conjugate to difference of Dolbeault degrees";

x::usage = "fugacity, conjugate to rank in Hua formula";

u::usage = "u[i,s]: s-th Cartan variable for i-th gauge group";

ut::usage = "ut[i]: Cartan variable u, rotated to the diagonal basis for flag";

Om::usage = "Om[gam_,y_] denotes the integer valued BPS index";

Omb::usage = "Omb[gam_,y_] denotes the rational BPS index";

OmT::usage = "OmT[gam_,y_] denotes the total single centered degeneracy with charge gam";

OmTRat::usage = "OmTRat[gam_,y_] gives the rational total invariant. Coincides with OmT[gam_,y_] if gam is primitive ";

OmS::usage = "OmS[gam_,y_,t_] denote the single centered degeneracy with charge gam. 
OmS[gam_,y_]=OmS[gam,y,1] is supposed to be y-independent, but the y-dependence must be retained till the end of the computation";

OmS2::usage = "OmS2[gam_,y_,t_] denote the single centered degeneracy with charge gam for 
mutated quiver ";

OmAtt::usage = "OmAtt[gam_,y_] denotes the attractor index with charge gam";

OmAttb::usage="OmAttb[gam_,y_] denotes the rational attractor index with charge gam";

Treeg::usage="Treeg[Li_,y_] denotes the tree index of n centers with charges Li";

HiggsG::usage = "HiggsG[gam_,y_] denotes the (unevaluated) stack invariant G_Higgs(gamma,y)";

Higgsg::usage = "Higgsg[Li_,y_] denotes the (unevaluated) Abelian stack invariant g_Higgs({alpha_i},y) for the list of charge vectors Li={alpha_i}";

Coulombg::usage = "Coulombg[Li_,y_] denotes the Coulomb index of n centers with charges Li";

CoulombH::usage = "CoulombH[Li_,Nvec_,y_] denotes the H-factor appearing in the formula for OmT[alpha_i] in terms of the single center degeneracies OmS[alpha_i,y]";

tau::usage = "tau denotes modulus of the elliptic curve";

q::usage = "q denotes Exp[2 Pi I tau]";

Theta::usage = "Theta[z_] represents the Jacobi Theta series Theta_1[z,tau]";

Eta::usage = "Eta represents the Dedekind eta function eta[tau]";

Eisenstein::usage = "Eisenstein[n_] represents the Eisenstein series E_n[tau] for n even, normalized as E_n = 1 + O(q)";

th::usage = "th[i_] denotes the i-th chemical potential for flavor symmetry";

h1::usage = "h1 denotes the first height parameter for brane tilings";

h2::usage = "h2 denotes the second height parameter for brane tilings";

h3::usage = "h3 denotes the third height parameter for brane tilings";

Phi::usage = "Phi[i,j,k] denotes the chiral field for the k-th arrow from i to j";


(* global variables *)

JKFrozenCartan::usage = "List of pairs {i,s} labelling frozen Cartan variables ";

JKFrozenRuleEuler::usage = "Rule for replacing the frozen u[i,s] by 0";

JKFrozenRuleRational::usage = "Rule for replacing the frozen u[i,s] by 1";

JKFrozenMask::usage = "Vector of booleans indicating non-frozen entries in JKListuAll ";

JKListu::usage = "List of non-frozen Cartan variables u[i,s] ";

JKListut::usage = "List of rotated Cartan variables ut[i]";

JKListuAll::usage = "List of all u[i,s] variables ";

JKListuDisplay::usage = "List of all u[i,s] variables, in Display mode ";

JKListAllPerms::usage = "List of partitions at each node (represented by a standard permutation) and corresponding multiplicity ";

JKListAllSings::usage= "Keeps track of singular hyperplanes for all permutations ";

JKListAllStableFlags::usage="Keeps track of stable flags for all permutations ";

JKChargeMatrix::usage = "JKChargeMatrix is the matrix of gauge charges, R-charges and multiplicities for chiral multiplets";

JKEta::usage = "Extended stability vector, perturbation from diagonal embedding of Cvec "; 

JKRelevantStableFlags::usage = "List of stable flags contributing to the Euler number, as computed by JKIndex or JKIndexSplit";

JKEuler::usage = "List of contributions of all stable flags to the Euler number, as computed by JKIndex or JKIndexSplit";

JKChiGenus::usage = "List of contributions of all stable flags to the chi-genus, as computed by JKIndex or JKIndexSplit";

JKVertexCoordinates::usage = "Coordinates of vertices for DisplayFlagTree";

JKVertexLabels::usage = "Labels of vertices for DisplayFlagTree";

BraneTilingsData::usage = "List of {name, Fan, hMat, Wp, Wm, v1, v2} for known brane tilings"; 



(** environment variables variables **)

$QuiverPerturb1::usage = "Inverse size of beta1 perturbation, default =50";

$QuiverPerturb2::usage = "Inverse size of beta2 perturbation, default =50*50*1000";

$QuiverPrecision::usage = "Precision to decide vanishing, default=0";

$QuiverNoLoop::usage = "Default=False, set to True if quiver can be assumed to have no scaling solutions ";

$QuiverTestLoop::usage = "Default=True, set to False to disable removal of CoulombH and OmS associated to non-scaling subquivers. Irrelevant if $QuiverNoLoop=True ";

$QuiverVerbose::usage = "Default=True, set to False to skip data consistency tests and messages ";

$QuiverMultiplier::usage = "Overall multiplier of DSZ matrix, default=1, could be matrix-valued";

$QuiverMultiplierAssumption::usage = "Default={}, specifies assumptions about entries in $QuiverMultiplier";

$QuiverDisplayCoulombH::usage = "Default=False, set to True in order that CoulombBranchFormula returns both Poincare polynomial and replacement rules for CoulombH ";

$QuiverRecursion::usage = "Default=1, set to 0 to use the old recursion scheme for CoulombF ";

$QuiverOmSbasis::usage = "Default=1, set to 0 to relax the assumption that OmS=1 for basis vectors, OmS=0 for multiples thereof ";

$QuiverMutationMult::usage = "Default=1, set to M>1 for generalized quiver mutations ";

$QuiverCoulombOpt::usage = "Default=1 (optimized CoulombIndexOpt); set to 0 for the old unoptimized evaluation of gCoulomb. Loading the add-on CoulombHiggsFast.m sets it to 2, in which case CoulombBranchFormula uses FastCoulombBranchFormula and compiled Coulomb indices for 5 or more centers";

$QuiverFlowTreeOpt::usage = "Default=3 (recursive evaluation of gTree by TreeIndexOpt), set to 0, 1 or 2 for alternate evaluation of gTree";

$QuiverFlowTreeMethod::usage = "Default=True (Reineke formula, EvalReinekeIndex, in NonAbelianFlowTreeFormula), set to False for using the Coulomb index (EvalCoulombIndex)";

$QuiverNoVM::usage = "Default=False, set to True to ignore vector multiplet poles in JKIndex and JKIndexSplit";

$QuiverTrig::usage = "Default=False, set to True to use trigonometric variables in JKIndex and JKIndexSplit";

$QuiverMaxPower::usage = "Maximal power in the q-expansion of the elliptic genus, set to k=0 initially ";
 
$QuiverOnlyMultipleBasisVector::usage = "If true, then ListAllPartitions will produce partitions involving only multiple of basis vectors";
  
$QuiverDisplayCrystal::usage ="Default=False, currently not used by the code (intended to make NCDTSeriesFromCrystal return also the list of crystals)";  

$QuiverVertexLabels::usage = "Specify the vertex labels to be used by PlotQuiver and PlotTiling";
  
(** Coulomb index computations **)

CoulombF::usage = "CoulombF[Mat_, Cvec_] returns the index of collinear solutions with DSZ products Mat, FI terms Cvec and trivial ordering.";

CoulombG::usage = "CoulombG[Mat_] returns the index of scaling collinear solutions with DSZ products Mat and trivial ordering. The total angular momentum Sum[Mat[i,j],j>i] must vanish ";

CoulombIndex::usage = "CoulombIndex[Mat_,PMat_,Cvec_,y_] returns the Coulomb index for n centers with DSZ products Mat, perturbed to PMat to lift accidental degeneracies, FI terms Cvec, angular momentum fugacity y ";

CoulombFOpt::usage = "CoulombFOpt[Mat_, Cvec_] returns the index of collinear solutions with DSZ products Mat, FI terms Cvec and trivial ordering.";

CoulombGOpt::usage = "CoulombGOpt[Mat_] returns the index of scaling collinear solutions with DSZ products Mat and trivial ordering. The total angular momentum Sum[Mat[i,j],j>i] must vanish ";

CoulombIndexOpt::usage = "CoulombIndexOpt[Mat_,PMat_,Cvec_,y_] returns the Coulomb index for n centers with DSZ products Mat, perturbed to PMat to lift accidental degeneracies, FI terms Cvec, angular momentum fugacity y ";

CoulombIndexNum::usage = "CoulombIndexNum[Mat_,PMat_,Cvec_,y_] returns the Coulomb index for n centers with DSZ products Mat, perturbed to PMat to lift accidental degeneracies,  FI terms Cvec, angular momentum fugacity y, computed numerically. Not for more than 6 centers.";

CoulombTestOrdering::usage = "CoulombTestOrdering[Mat_,Cvec_,Li_] looks numerically for collinear solutions of Coulomb problem with DSZ matrix Mat, FI terms Cvec, and ordering Li (a permutation of Range[Length[Mat]]). Not for more than 5 centers.";

CoulombFNum::usage = "CoulombFNum[Mat_,Cvec_] computes numerically the index F of collinear solutions,assuming DSZ matrix Mat and FI terms Cvec. Not for more than 5 centers.";

CoulombGNum::usage = "CoulombGNum[Mat_] computes numerically the index G of scaling collinear solutions,assuming DSZ matrix Mat. The total angular momentum Sum[Mat[i,j],j>i] must vanish. Not for more than 6 centers.";

EvalCoulombIndex::usage="EvalCoulombIndex[Mat_,PMat_,Cvec_,f_] evaluates the Coulomb indices Coulombg[{alpha_i}] appearing in g using DSZ matrix Mat, deformed to PMat, rescaled by $QuiverMultiplier, and FI terms Cvec";

EvalCoulombIndexAtt::usage="EvalCoulombIndexAtt[Mat_,PMat_,f_] evaluates the Coulomb indices Coulombg[{alpha_i}] appearing in g using DSZ matrix Mat, deformed to PMat, rescaled by $QuiverMultiplier, in the respective attractor chamber computed from PMat";

EvalCoulombIndexNum::usage="EvalCoulombIndexNum[Mat_,PMat_,Cvec_,f_] evaluates the Coulomb indices Coulombg[{alpha_i}] appearing in g using DSZ matrix Mat, deformed to PMat, rescaled by $QuiverMultiplier, and FI terms Cvec, using numerical search ";

(** Coulomb branch formula **)

CoulombBranchFormula::usage = "CoulombBranchFormula[Mat_,Cvec_,Nvec_] expresses the Dolbeault polynomial of a quiver with dimension vector Nvec in terms of the single center degeneracies OmS[alpha_i,t] using the Coulomb branch formula, computing all CoulombH factors recursively using the minimal modification hypothesis. Also provides list of CoulombH factors if $QuiverDisplayCoulombH is set to True ";

CoulombBranchFormulaFromH::usage = "CoulombBranchFormulaFromH[Mat_,Cvec_,Nvec_,R_] expresses the Dolbeault polynomial of a quiver with dimension vector Nvec in terms of the single center degeneracies OmS[alpha_i,y] using the Coulomb branch formula, using CoulombH factors provided in replacement rule R ";

QuiverPoincarePolynomial::usage = "QuiverPoincarePolynomial[gam_,y_] expresses the Dolbeault polynomial of a quiver with dimension vector gam in terms of the total single center degeneracies OmT[alpha_i,y] and Coulomb indices Coulombg[{alpha_i},y]. If gam is primitive, QuiverPoincarePolynomial[gam,y] coincides with QuiverPoincarePolynomialRat[gam,y].";

QuiverPoincarePolynomialRat::usage = "QuiverPoincarePolynomialRat[gam_,y_] expresses the rational Dolbeault polynomial of a quiver with dimension vector gam in terms of the total single center degeneracies OmT[alpha_i,y] and Coulomb indices Coulombg[{alpha_i},y]";

QuiverPoincarePolynomialExpand::usage ="QuiverPoincarePolynomialExpand[Mat_,PMat_,Cvec_,Nvec_,Q_]evaluates the Coulomb indices Coulombg[{alpha_i}] and expresses the total single center degeneracies OmT[alpha_i,y] in terms of the single center degeneracies OmS[alpha_i,y] and the CoulombH factors inside the Poincare polynomial Q ";

ListCoulombH::usage = "ListCoulombH[Nvec_,Q_] returns a pair {ListH,ListC} where ListH is a list of CoulombH factors possibly appearing in the Poincare polynomial Q of a quiver with dimension vector  Nvec, and ListC is the list of coefficients which multiply the monomials in OmS[alpha_i,y] canonically associated to the CoulombH factors in Q. ";

SolveCoulombH::usage = "SolveCoulombH[ListH_,ListC_,soH_] returns a list of replacement rules for the CoulombH factors in ListH, applying the minimal modification hypothesis to the corresponding coefficient in ListC. The last argument soH is a replacement rule for CoulombH factors associated to subquivers. ";

(** Higgs branch formula **)

HiggsBranchFormula::usage = "HiggsBranchFormula[Mat_,Cvec_,Nvec_] computes the Poincare polynomial of a quiver with DSZ matrix Mat, FI parameters Cvec, dimension vector Nvec using Reineke's formula. Accurate only for quivers without closed loops.";

StackInvariant::usage = "StackInvariant[Mat_,Cvec_,Nvec_,y_] gives the stack invariant of a quiver with DSZ matrix Mat, dimension vector Nvec and FI parameters Cvec computed using Reineke's formula ";

StackInvariantGen::usage = "StackInvariantGen[Mat_,Cvec_,Nvec_,y_] gives the stack invariant of a quiver with exchange matrix Mat, dimension vector Nvec and FI parameters Cvec computed using Reineke's formula ";

StackInvariantFast::usage = "StackInvariantFast[Mat_,Cvec_,Nvec_,y_] gives the stack invariant of a quiver with exchange matrix Mat, dimension vector Nvec and FI parameters Cvec computed using Reineke's fast algorithm ";

AbelianStackInvariant::usage = "AbelianStackInvariant[Mat_,Cvec_,y_] gives the Abelian stack invariant of a quiver with DSZ matrix Mat and FI parameters Cvec computed using Reineke's formula ";

QFact::usage = "QFact[n_,y_] represents the unevaluated q-deformed Factorial ";

QDeformedFactorial::usage = "QDeformedFactorial[n_,y_] gives the q-deformed factorial ";

EvalQFact::usage = "EvalQFact[f_] replaces QFact[n_,y_] with QDeformedFactorial[n,y] everywhere in f ";

EulerForm::usage = "EulerForm[Mat_] gives the Euler (Ringel-Tits) form constructed from the DSZ matrix Mat ";

(* mutations *)
Mutate::usage = "Mutate[Mat_,klist_] mutates the DSZ matrix Mat with respect to nodes in klist ";

MutateRight::usage = "MutateRight[Mat_,Cvec_,Nvec_,klist_] mutates the quiver with respect to nodes in klist ";

MutateLeft::usage = "MutateLeft[Mat_,Cvec_,Nvec_,klist_] mutates the quiver with respect to nodes in klist ";

OmSToOmS2::usage = "OmSToOmS2[f_] replaces OmS[gam,...] by OmS2[gam,...] everywhere in f ";

MutateRightOmS::usage = "MutateRightOmS[Mat_,k_,f_] replaces every OmS[gam] by OmS2[gam'] where gam'=gam+max(0,<gam,gam_k>) gam_k, except when gam is collinear with gam_k ";

MutateRightOmS2::usage = "MutateRightOmS2[Mat_,k_,f_] replaces every OmS2[gam] by OmS[gam'] where gam'=gam+max(0,<gam,gam_k>) gam_k, except when gam is collinear with gam_k ";

MutateLeftOmS::usage = "MutateLeftOmS[Mat_,k_,f_] replaces every OmS[gam] by OmS2[gam'] where gam'=gam+max(0,-<gam,gam_k>) gam_k, except when gam is collinear with gam_k ";

MutateLeftOmS2::usage = "MutateLeftOmS2[Mat_,k_,f_] replaces every OmS2[gam] by OmS[gam'] where gam'=gam+max(0,-<gam,gam_k>) gam_k, except when gam is collinear with gam_k ";

DropOmSNeg::usage = "DropOmSNeg[f_] replaces every OmS[gam] and OmS2[gam] by zero any time gam contains a negative entry ";

CompareDSZMatrices::usage = "CompareDSZMatrices[Mat1_,Mat2_] gives a list of permutations P such that Mat1=Mat2[[P,P]], if they exist"; 

(* Hua formula *)

HuaFormula::usage = "HuaFormula[Mat_,Nvec_] computes the generating function of A-polynomials with dimensions up to Nvec ";

PartitionWeight::usage="PartitionWeight[pa_]computes the weight of a partition in Hua's formula ";

PartitionPairing::usage="PartitionPairing[pa1_,pa2_] computes the pairing between two partitions ";

AllPartitions::usage="AllPartitions[d_] constructs all partitions with entries less than d ";

HuaTermMult::usage="HuaTermMult[Mat_,ListPa_] computes the contribution of one set of partitions to Hua's formula ";

(* Jeffrey-Kirwan residue formula *)

JKIndex::usage = "JKIndex[ChargeMatrix_,Nvec_,Etavec_] computes the chi_y genus of the GLSM with given charge matrix, dimension vector and stability parameter; returns the list of contributions of the relevant stable flags (also stored in JKChiGenus), whose sum is the chi_y genus ";

JKIndexSplit::usage = "JKIndexSplit[ChargeMatrix_,Nvec_,Etavec_,SplitNodes_] computes the chi_y genus of the GLSM with given charge matrix, dimension vector and stability parameter, using Cauchy's formula for the nodes listed in SplitNodes ";

JKStableFlagsFromBlocks::usage = "JKStableFlagsFromBlocks[dim_, charges_, eta_, root_] computes a list of stable flags of total dimension dim-1 in the space generated by charges, where charges are vectors of length dim which should be reduced to dimension dim-1 by ignoring the root entry, for stability vector eta of length dim. Each flag is of the form {list of block operations, sign(det(kappa))} where kappa is the matrix generated by the reduced charges taken in order of the flag and where each block operation attaches a new block to a root block and is written as {root block, new block}, with blocks being lists of nodes. ";

JKResidueFromBlocks::usage = "JKResidueFromBlocks[data, positions, flag, root, jacobian] computes the Jeffrey-Kirwan residue from the linear data of the integrand as given by JKLinearIntegrandData, the position of each variable, the stable flag to use to compute the residue as given by JKStableFlagsFromBlocks, the root corresponding the the frozen variable in the integral, and the optional jacobian (default False) set to True if the integral has to be taken with respect to du/u. ";

JKEllipticResidueFromBlocks::usage= "JKEllipticResidueFromBlocks[data, positions, flag, root] computes the elliptic Jeffrey-Kirwan residue from the linear data of the integrand as given by JKLinearIntegrandData in elliptic mode, the position of each variable, the stable flag to use to compute the residue as given by JKStableFlagsFromBlocks, and the root corresponding to the frozen variable in the integral. ";

JKGenericResidueFromBlocks::usage = "JKGenericResidueFromBlocks[integrand, variables, positions, flag] computes the iterated residue from the integrand in variables, where the residue is taken for the variables going around the positions, taken in the order of the flag as returned by JKStableFlagsFromBlocks. ";

JKResidueAtSingularity::usage = "JKResidueAtSingularity[crystal_, hMat_, potential_, etas_, mode_, hrule_] computes the Jeffrey-Kirwan residue for the Euler or chi_y genus depending on mode for the crystal of the form {atoms, root} with atoms a list of {node, height}, for the quiver described by height matrix hMat, where potential is either the full superpotential, a monomial of the potential or the degree of the potential, where etas is a list of perturbed stability vectors, and where hrule can be specified to choose the formal variables in the end result. ";

JKInvariantsFromNode::usage = "JKInvariantsFromNode[hMat, potential, eta, order, node, mode, prohibitedNodes, hrule] computes an associator of invariants for the BPS index/chi_y genus/elliptic genus depending on the mode up to the given order, given a quiver of height matrix hMat with potential described by either the full superpotential, a monomial of the potential or the degree of the potential, starting at node, where eta is either the stability vector or a function associating to any dimension vector a stability vector. prohibitedNodes is an optional list of nodes that should not be visited, and hrule is an optional rule to specify the multiplicative formal variables in chi_y mode. ";

JKResidueFromNode::usage = "JKResidueFromNode[hMat_, potential_, eta_, order_, node_, mode_, simplify_, prohibitedNodes_, hrule_] computes the partition function for the index (chi_y genus if mode is 'ChiY' or elliptic genus if mode is 'Elliptic' instead of 'Euler' as by default) of the quiver with potential described by the height matrix hMat up to the given order, starting from node, where potential describes either the full superpotential, a monomial of the potential or the degree of the potential, where eta is either the stability vector or a function associating to any dimension vector a stability vector, simplify optionally simplifies the coefficients, prohibitedNodes optionally specifies a list of nodes that the algorithm will not visit, and hrule optionally gives custom variables for the chi_y genus. ";

JKResidueFromCrystals::usage = "JKResidueFromCrystals[hMat_, potential_, eta_, order_, mode_, simplify_, hrule_] computes the partition function for the index (chi_y genus if mode is 'ChiY' or elliptic genus if mode is 'Elliptic' instead of 'Euler' as by default) of the quiver with potential described by the height matrix hMat up to the given order, where potential describes either the full superpotential, a monomial of the potential or the degree of the potential, where eta is either the stability vector or a function associating to any dimension vector a stability vector, simplify optionally simplifies the coefficients, and hrule optionally gives custom variables for the chi_y genus. ";

FramedJKResidue::usage = "FramedJKResidue[hMat_, potential_, eta_, order_, framingArrows_, mode_, simplify_, hrule_] computes the framed partition function for the index (chi_y genus if mode is 'ChiY' or elliptic genus if mode is 'Elliptic' instead of 'Euler' as by default) of the quiver with potential described by the height matrix hMat up to the given order, where potential describes either the full superpotential, a monomial of the potential or the degree of the potential, eta describes the stability parameters, framingArrows lists the framing arrows, simplify optionally simplifies the coefficients, and hrule optionally gives custom variables for the chi_y genus. ";

D6FramedJKResidue::usage = "D6FramedJKResidue[hMat_, potential_, i_, eta_, Nn_, mode_, simplify_, hrule_] computes the D6-framed partition function for the index (chi_y genus if mode is 'ChiY' or elliptic genus if mode is 'Elliptic' instead of 'Euler' as by default) of the quiver with potential described by the height matrix hMat and framed at node i up to the given order, where potential describes either the full superpotential, a monomial of the potential or the degree of the potential, eta describes the stability parameters, simplify optionally simplifies the coefficients, and hrule optionally gives custom variables for the chi_y genus. ";

D4FramedJKResidue::usage = "D4FramedJKResidue[hMat_, potential_, i_, j_, k_, eta_, Nn_, mode_, simplify_, hrule_] computes the D4-framed partition function for the index (chi_y genus if mode is 'ChiY' or elliptic genus if mode is 'Elliptic' instead of 'Euler' as by default) of the quiver with potential described by the height matrix hMat and framed at arrow Phi[i,j,k] up to the given order, where potential describes either the full superpotential, a monomial of the potential or the degree of the potential, eta describes the stability parameters, simplify optionally simplifies the coefficients, and hrule optionally gives custom variables for the chi_y genus. ";

ChiYFromJKResidue::usage = "ChiYFromJKResidue[hMat_, potential_, eta_, order_, weight_] computes the chi_y genus for the quiver with potential described by the height matrix hMat and for the stability vector eta, up to order, with the specified weight as a two-vector or as a combination of formal variables. ";

JKInitialize::usage = "JKInitialize[Mat_,RMat_,Cvec_,Nvec_] initializes the internal variables "; 

JKToricInitialize::usage = "JKToricInitialize[hMat_, fMat_, Cvec_, Nvec_] initializes the internal variables for a toric quiver. If Cvec only gives stability parameters for the quiver, the non-commutative chamber is automatically chosen; OptionalWeights are the numerical values substituted for h1,h2 ";

UpdateJKList::usage = "UpdateJKList[Nvec_] updates the internal variable listing the u[i,j]";

EtaVectorFromEtas::usage = "EtaVectorFromEtas[atomTypeList_, etas_, Nvec_] computes the eta (expanded stability) vector for dimension vector Nvec, where atomTypeList specifies in which order the atoms appear and etas give a list of already perturbed numbers";

FlagResidue::usage = "FlagResidue[Integrand_, positions_, order_, correspondence_] computes the flag residue of the integrand at the given positions in the order given, where the n^th variable's name is correspondence[[n]]";

JKPotentialDegree::usage = "JKPotentialDegree[hMat, Potential] computes the degree of the potential for a quiver with height matrix hMat, where Potential is either a monomial of the potential, the full potential or the potential's degree directly. ";

JKLinearIntegrandData::usage = "JKLinearIntegrandData[hMat, Potential, Nvec, mode, hrule] computes the integrand in the residue formula for the index in mode 'Euler', for the chi_y genus in mode 'ChiY' and for the elliptic genus in mode 'Elliptic', for a quiver with height matrix hMat, dimension vector Nvec, where Potential is either the potential's degree or directly a monomial or the full potential, and where hrule can be specified to choose the formal variables in the end result. The integrand is a list {prefactor, variables, const, vector, power} where const, vector and power are lists with one element per factor in the integrand, each factor of the form (vector.variables + const)^power (put in a shifted theta function for the Elliptic mode). ";

ZEuler::usage="ZEuler[ChargeMatrix,Nvec] computes the integrand in the residue formula for the index ";
 
ZRational::usage= "ZRational[ChargeMatrix,Nvec] constructs the integrand in the residue formula for the chi_y genus in rational representation ";

ZTrig::usage= "ZTrig[ChargeMatrix,Nvec] constructs the integrand in the residue formula for the chi_y genus in trigonometric representation ";

ZElliptic::usage= "ZElliptic[ChargeMatrix,Nvec] constructs the integrand in the residue formula for the elliptic genus ";

ZEulerFromQuiver::usage="ZEulerFromQuiver[hMat, Potential, Nvec] constructs the integrand in the residue formula for the index, for a quiver with height matrix hMat, dimension vector Nvec, and where Potential is either the potential's degree or directly a monomial or the full potential";

ZRatFromQuiver::usage="ZRatFromQuiver[hMat, Potential, Nvec] constructs the integrand in the residue formula for the chi_y genus in rational representation, for a quiver with height matrix hMat, dimension vector Nvec, and where Potential is either the potential's degree or directly a monomial or the full potential";

ZEllipticFromQuiver::usage="ZEllipticFromQuiver[hMat_, Potential_, Ndim_] constructs the integrand in the residue formula for the elliptic genus, for a quiver with height matrix hMat, dimension vector Ndim, and where Potential is either the potential's degree or directly a monomial or the full potential";

ZEulerPartial::usage="ZEulerPartial[ChargeMatrix,Nvec,ListPerm] constructs the partial contribution to the integrand in the residue formula for the index, corresponding to the partitions Listperm at each node; the sum over all permutations reproduces ZEuler[ChargeMatrix,Nvec]";

ZRationalPartial::usage= "ZRationalPartial[ChargeMatrix_,Nvec_,ListPerm_] constructs the partial contribution to the integrand in the residue formula for the chi_y genus in rational representation, corresponding to the partitions Listperm at each node; the sum over all permutations reproduces ZRational[ChargeMatrix,Nvec]";

ZTrigPartial::usage="ZTrigPartial[ChargeMatrix,Nvec,ListPerm] constructs the partial contribution to the integrand in the residue formula for the chi_y genus in trigonometric representation, corresponding to the partitions Listperm at each node; the sum over all permutations reproduces ZTrig[ChargeMatrix,Nvec]";

ZEllipticPartial::usage="ZEllipticPartial[ChargeMatrix,Nvec,ListPerm] constructs the partial contribution to the integrand in the residue formula for the elliptic genus, corresponding to the partitions Listperm at each node; the sum over all permutations reproduces ZElliptic[ChargeMatrix,Nvec]";

JKResidueRational::usage= "JKResidueRational[StableFlag_,f_] computes sign(det kappa) times the iterated residue of f (in rational representation) at the stable flag StableFlag={Inter,Flag,QT,kappa} produced by FindStableFlags ";  

JKResidueTrig::usage ="JKResidueTrig[StableFlag_,f_] computes sign(det kappa) times the iterated residue of f (in trigonometric representation) at the stable flag StableFlag={Inter,Flag,QT,kappa} produced by FindStableFlags ";  

FindSingularities::usage = "FindSingularities[ChargeMatrix_] constructs the list of singular hyperplanes for the specified charge matrix ";

FindStableFlags::usage = "FindStableFlags[Inter_,ListHyper_,Nvec_,Etavec_] constructs the list of stable flags with stability parameter Etavec from the specified intersection and list of singular hyperplanes ";

FindStableDomains::usage = "FindStableDomains[Inter_,ListHyper_,Nvec_,Etavec_] gives the stability conditions for each flag at given singularity ";

ExpandTheta::usage = "ExpandTheta[f_] replaces Theta[z] and Eta by its Fourier expansion up to order q^$QuiverMaxPower, using both q and tau variables ";

ThetaDerivativeAtZero::usage = "ThetaDerivativeAtZero[k] computes the kth derivative of Theta at 0 ";

qSeries::usage = "qSeries[f_] computes the Fourier expansion of f[q,tau] up to order q^$QuiverMaxPower";

DisplayFlagList::usage = "DisplayFlagList[ListFlags_] displays the list of (intersection point, stable flag, sign)";

DisplaySingList::usage = "DisplaySingList[ListSings_] displays the list of list of (intersection point, intersecting hyperplanes, projective test)";

DisplayFlagListDegrees::usage = "DisplayFlagListDegrees[ListSings_,NumSing_,ListFlags_] displays the list of (intersection point, stable flag, sign, multidegree), with the multidegree computed by FindMultiDegree";

FindMultiDegree::usage = "FindMultiDegree[ListSings_,NumSing_,Inter_,StableFlag_] computes the multidegree of the integrand at the intersection point Inter along the stable flag StableFlag, i.e. for each step of the iterated residue the number of vanishing denominator hyperplanes (from ListSings) minus the number of vanishing numerator hyperplanes (from NumSing), weighted by multiplicity";

DisplayFlagTree::usage = "DisplayFlagTree[f_] displays flag f as a spanning tree";

FlavoredRMatrix::usage= "FlavoredRMatrix[Mat_] constructs the matrix of R charges with generic flavor potentials, assuming no oriented loops";

(* Flow tree formula *)

FlowTreeFormula::usage = "FlowTreeFormula[Mat_,Cvec_,Nvec_] computes the index of a quiver with DSZ matrix Mat, stability parameters Cvec and dimension vector Nvec in terms of attractor indices";

FlowTreeFormulaRat::usage = "FlowTreeFormulaRat[Mat_,Cvec_,Nvec_,y_] computes the rational index of a quiver with DSZ matrix Mat, stability parameters Cvec and dimension vector Nvec in terms of rational attractor indices";

TreePoincarePolynomialRat::usage = "TreePoincarePolynomialRat[gam_,y_] expresses the rational BPS index in terms of attractor indices and tree index ";

TropicalVertex::usage="TropicalVertex[m_,{n1_,n2_},LiOm1_,LiOm2_] computes the index Omega[n1 gam1+n2 gam2] for an outgoing ray created by scattering of 2 vectors gam1, gam2 with Dirac product m>0, assuming that Om[p gam1,y] is given by the p-th entry in LiOm1, and similarly for gam2";

EvalTreeIndex::usage="EvalTreeIndex[Mat_,Cvec_,f_] evaluates any Treeg[Li,y] appearing in f using TreeIndexOpt[] (or TreeIndex[] if $QuiverFlowTreeOpt is not 3) with arguments computed from the full DSZ matrix Mat and the stability parameters Cvec ";

TreeIndex::usage="TreeIndex[Mat_,Cvec_,y_] computes the tree index by summing all partial tree indices computed using TreeF[]";

TreeIndexOpt::usage="TreeIndexOpt[Mat_,Cvec_,y_] computes the tree index by summing all planar binary trees using TreeIndexRecursive[]";

TreeIndexRecursive::usage="TreeIndexRecursive[Mat_,Cvec_,Nvec_,y_] recursively constructs the sum over planar binary trees with leaves decorated by basis vectors summing up to Nvec";

TreeF::usage="TreeF[Mat_,Cvec_] computes the partial tree index by summing over stable planar trees using PlaneTreeSign[]";

PlaneTreeSign::usage="PlaneTreeSign[Mat_,Cvec_,Li_] computes the contribution to the partial tree index from the grouping Li recursively ";

TreeFAlt1::usage="TreeFAlt1[Mat_,Cvec_] computes the partial tree index by summing over stable planar trees using the first alternative recursion ";

TreeFAlt2::usage="TreeFAlt2[Mat_,Cvec_] computes the partial tree index by summing over stable planar trees using the second alternative recursion ";

TreeFAlt1Att::usage="TreeFAlt1Att[Mat_] computes the attractor contribution to the partial tree index appearing in the first alternative recursion ";

TreeFAlt2Att::usage="TreeFAlt2Att[Mat_] computes the attractor contribution to the partial tree index appearing in the second alternative recursion ";

PlaneTreeSplitList::usage="PlaneTreeSplitList[n_] constructs all splittings of Range[1,n] appearing in the alternative recursions for the partial tree index ";

DSZProdAbelian::usage="DSZProdAbelian[Mat_,Li1_,Li2_] computes the DSZ product for two vectors labelled by list of vertices ";

SubDSZAbelian::usage="SubDSZAbelian[Mat_,Li_] computes the DSZ matrix for the subquiver labelled by a list of vertices ";

SubCvecAbelian::usage="SubCvecAbelian[Cvec_,Li_] is obsolete, use SubFIAbelian instead";

SubFIAbelian::usage="SubFIAbelian[Cvec_,Li_] computes the stability parameters $c_i$ for the subquiver labelled by a list of vertices ";

NonAbelianFlowTreeFormula::usage="NonAbelianFlowTreeFormula[Mat_,Cvec_,Nvec_] expresses the rational invariant in terms of rational tree invariants using the non-Abelian flow tree formula"; 

ListFirstWalls::usage="ListFirstWalls[Mat_,Cvec_,Nvec_] gives a list of {{gamL,nL},{gamR,nR}}, with gamL, gamR primitive and Nvec=nL gamL+nR gamR, corresponding to the walls encountered in the attractor flow from Cvec";

EvalReinekeIndex::usage="EvalReinekeIndex[Mat_,Cvec_,f_] evaluates all Coulombg factors in f using Reineke's formula for Abelian stack invariants";

ReinekeIndex::usage="ReinekeIndex[Mat_,Cvec_,y_] computes the Abelian stack invariant after perturbing Cvec";

(* Attractor tree formula *)

AttractorTreeFormula::usage="AttractorTreeFormula[Mat_,Cvec_,Nvec_] computes the index of a quiver with DSZ matrix Mat, stability parameters Cvec and dimension vector Nvec in terms of attractor indices.";

AttractorTreeFormulaRat::usage="AttractorTreeFormulaRat[Mat_,Cvec_,Nvec_] computes the rational index of a quiver with DSZ matrix Mat, stability parameters Cvec and dimension vector Nvec in terms of rational attractor indices.";

AttractorIndex::usage="AttractorIndex[Mat_,Cvec_,y_] evaluates the Attractor index as a sum over rooted trees with valency greater or equal to 3.";

EvalAttractorIndex::usage="EvalAttractorIndex[Mat_,Cvec_,f_] evaluates any Treeg[Li_,y_] appearing in f using AttractorIndex.";

AttractorF::usage="AttractorF[ListVertices_,Mat_,Cvec_] computes the partial Attractor index by summing over rooted planar trees; the first argument supplies the list of vertices in each tree, computed by AttractorTreeVertices ";

Attractorg::usage="Attractorg[Mat_,Cvec_] computes the sign factor assigned to a given vertex in a Attractor tree, with Sign[0]^m replaced by 1/(m+1) if m even, or 0 if m odd ";

AttractorTreeList::usage="AttractorTreeList[n_] constructs the list of rooted planar trees with valency greater or equal to 3, represented as groupings of {1,..,n}";

AttractorTreeVertices::usage="AttractorTreeVertices[t_] constructs the list of {vertex, { children}} in the rooted planar tree t, the last one in the list being for the root vertex.";

AttractorTreeTriples::usage="AttractorTreeTriples[t_] constructs the list of {left vertex, right vertex, parent} in the rooted planar tree t.";

SimplifyOmAttbasis::usage="SimplifyOmAttbasis[f_] replaces OmAtt[gam_,y_] by 1 if gam is a basis vector, or 0 if gam is a multiple of a basis vector.";



(* for Jeffrey-Kirwan residue formula *)
ChargeMatrixFromQuiver::usage = "ChargeMatrixFromQuiver[Mat_,RMat_,Nvec_] constructs the charge matrix for a quiver with DSZ matrix Mat, R-charge matrix RMat, and dimension vector Nvec; do not forget to set JKFrozenCartan={{1,1}} to decouple the overall U(1)";

ChargeMatrixFromToricQuiver::usage = "ChargeMatrixFromToricQuiver[hMat_, ffMat_, Nvec_] constructs the charge matrix for a toric quiver with height matrix hMat, framing matrix fMat, and dimension vector Nvec; do not forget to set JKFrozenCartan to decouple the overall U(1); OptionalWeights are the numerical values substituted for h1,h2";

CompleteChargeMatrix::usage= "CompleteChargeMatrix[ChargeMatrix_,Nvec_] constructs the extended charge matrix consisting of chiral multiplets and vector multiplets ";

PartialChargeMatrix::usage= "PartialChargeMatrix[ChargeMatrix_,Nvec_,perm_] constructs the extended charge matrix consisting of chiral multiplets and vector multiplet contributions associated to the permutations perm ";

CompleteChargeNumMatrix::usage= "CompleteChargeNumMatrix[ChargeMatrix_,Nvec_] constructs the extended numerator charge matrix consisting of chiral multiplets and vector multiplets ";

PartialChargeNumMatrix::usage= "PartialChargeNumMatrix[ChargeMatrix_,Nvec_,perm_] constructs the extended numerator charge matrix consisting of chiral multiplets and vector multiplet contributions associated to the permutations perm ";

SameFlagQ::usage= "SameFlagQ[Q1_,Q2_] tests if the flags Q1 and Q2 (represented by square charge matrices) are equivalent ";

LegCharge::usage= "LegCharge[Nvec_,{i_,ii_},{j_,jj_}] constructs a charge vector with 1 in position {i,ii} and -1 in position {j,jj}";

TrimChargeTable::usage= "TrimChargeTable[ChargeMatrix_] removes the last two columns and frozen entries in charge matrix ChargeMatrix ";

FindIntersection::usage="FindIntersection[Sing_] computes the intersection points of the hyperplanes listed in Sing on the cylinder ";

FindDegrees::usage="FindDegrees[ListSings_,NumSing_] computes the degrees at the various intersection points ";

FlagToHyperplanes::usage = "FlagToHyperplanes[Sing_] translates the flag Sing, given as r-plet of charge vectors, into a list of linear combinations of Cartan variables ";

PartitionToPermutation::usage = "PartitionToPermutation[pa_] translates the partition pa into a standard permutation ";

PermutationToPartition::usage = "PermutationToPartition[perm_] translates the standard permutation perm into a partition ";

PartitionMultiplicity::usage="PartitionMultiplicity[pa_] computes the number of permutations of Plus@@pa elements with cycle type given by the partition pa";

ListPermutationsWithMultiplicity::usage = "ListPermutationsWithMultiplicity[Nvec_] computes the list of all multi-partitions of Nvec, represented by a standard permutation, and their multiplicity ";

ListHyperplanesIntersectingAt::usage = "ListHyperplanesIntersectingAt[ListSings_,Inter_] collects all the hyperplanes in ListSings which intersect at Inter ";

TestProjectiveIntersection::usage = "TestProjectiveIntersection[ListSings_,Inter_] tests if the intersection point Inter of the hyperplanes listed in ListSings is projective ";

CollectHyperplanes::usage = "CollectHyperplanes[ListInterrplets_,Inter_] collects all the hyperplanes from ListInterrplets, which intersect at the point Inter ";

TestStableFlag::usage = "TestStableFlag[ListHyper_,Flag_,Etavec_] tests if the flag Flag constructed out of the hyperplanes in ListHyper is stable with respect to Etavec ";

ResidueFast::usage = "ResidueFast[f_,{x_,x0_}] computes the residue of f at x=x0, without simplifying the result";

(* for Joyce formula *)

JoyceSongFormula::usage="JoyceSongFormula is obsolete, please use JoyceFormula instead"; 

JoyceFormula::usage="JoyceFormula[Mat_,Cvec1_,Cvec2_,f_] replaces all Omb[gam,y] and HiggsG[gam,y] in f, all assumed to refer to stability Cvec1, with their corresponding values at Cvec2, using the Joyce-Song formula";

JoyceIndex::usage="JoyceIndex[Mat_,Li_,Cvec1_,Cvec2_,y_] computes the index gJoyce appearing in the Joyce-Song formula";

JoyceIndexAlt::usage="JoyceIndexAlt[Mat_,Li_,Cvec1_,Cvec2_,y_] computes the index gJoyce appearing in the Joyce-Song formula for y->1, generalized naively to y<>1;";

SFactor::usage="SFactor[Li_,Cvec1_,Cvec2_] computes the factor S appearing in the definition of gJoyce";

UFactor::usage="UFactor[al_,Cvec1_,Cvec2_] computes the factor U appearing in the definition of gJoyce";

LFactor::usage="LFactor[Mat_,Li_,y_] computes the factor L appearing in the Joyce-Song formula as y->1";

Slope::usage="Slope[Nvec_,Cvec_] computes the slope Sum[Nvec[i]Cvec[i]]/Sum[Nvec[i]] ";

GaugeMotive::usage="GaugeMotive[Nvec_,y_] computes the motive of gauge group Prod_i GL[Nvec[[i]]]";

DTSpectrumFromOmAtt::usage="DTSpectrumFromOmAtt[Mat_,Cvec_,Nvec_] computes all rational invariants with dimension vector less or equal to Nvec; the result is a list of replacement rules Omb[gam_,y_]:> (result)";

TrivialStackInvariant::usage="TrivialStackInvariant[Mat_,Cvec_,Nvec_] computes the stack invariant for trivial stability condition, in terms of the rational invariants Omb[gam,y] for stability Cvec";


(* for framed invariants *)

NCDTSeriesFromOmS::usage="NCDTSeriesFromOmS[Mat_, Framing_, Nmin_,Nmax_] constructs the generating function of NCDT invariants for the quiver with DSZ matrix Mat and framing vector Framing using the Coulomb branch formula, for dimension vectors from Nmin up to Nmax.";

NCDTSeriesFromOmAtt::usage="NCDTSeriesFromOmAtt[Mat_, Framing_, Nmin_,Nmax_] constructs the generating function of NCDT invariants for the quiver with DSZ matrix Mat and framing vector Framing using the Flow Tree formula, for dimension vectors from Nmin up to Nmax.";

NCDTSeriesFromCrystal::usage="NCDTSeriesFromCrystal[hMat_, fMat_, theta_, phi_, Nn_] or NCDTSeriesFromCrystal[hMat_, fMat_, actionWeight_, Nn_] constructs the generating function of refined NCDT invariants for the quiver with height matrix hMat and framing data fMat using the refined Quiver Yangian algorithm with C^* action determined by the angles theta and phi or directly by the weight actionWeight, for dimension vectors with height up to Nn. Set theta=0, or give zero weight along h3, for an action preserving the superpotential.";

UnrefinedSeriesFromCrystal::usage="UnrefinedSeriesFromCrystal[hMat_,fMat_,Nn_] constructs the generating function of unrefined NCDT invariants (y=1) or molten crystals (y=-1) for the quiver with height matrix hMat and framing data fMat using the Quiver Yangian algorithm, for dimension vectors with height up to Nn.";

D4FramedNCDTSeries::usage="D4FramedNCDTSeries[hMat_,Wp_,Wm_,i_,j_,k_,Nn_] constructs the generating function of refined NCDT invariants with a D4 framing for dimension vectors up to Nn, for the quiver with height matrix hMat and potential Wp-Wm, with the D4 framing associated to the arrow Phi[i,j,k]. If this arrow does not correspond to any non-compact 4-cycle, an error will pop-up.";

D6FramedNCDTSeries::usage="D6FramedNCDTSeries[hMat_,Wp_,Wm_,i_,Nn_,weight_,maxWeightIter_] constructs the generating function of refined NCDT invariants with a D6 framing in node i for dimension vectors up to Nn, for the quiver with height matrix hMat and potential Wp-Wm. If no weight is specified, the default weight -h1+h2/Sqrt[2] is used. The algorithm checks whether the weight is general or not up to order Min[Nn,maxWeightIter], where maxWeightIter is set to 4 by default.";

FramedHeightMatrix::usage="FramedHeightMatrix[hMat_,Arrows_] constructs the height matrix of the quiver described by hMat with an additional framing node in position 1. Arrows is an optional list of arrows {i,j,w} from i to j with weight w to add to the framed quiver, where the framing node is numbered 0";

D6Framing::usage="D6Framing[hMat_,i_] constructs the framing data fMat for a D6-brane associated to node i";

D4Framing::usage="D4Framing[hMat_,i_,j_,k_] constructs the framing data for a D4-brane associated to arrow Phi_{ij}^k";

D4FramingDictionary::usage="D4FramingDictionary[hMat_,Wp_,Wm_] or D4FramingDictionary[hMat_,Perfs_] constructs the dictionary from the corners of the toric fan (associated to the quiver with height matrix hMat and with potential Wp-Wm or with perfect matchings Perfs) to the associated D4 framings. Explicitly, it returns a list L such that L[[i]] is a list of all arrows defining D4 framings associated to the i-th toric corner, where the order of the corners is given by applying ExternalPoints and DualFan together.";

FramedDSZ::usage="FramedDSZ[Mat_,Framing_] constructs the DSZ matrix of the framed quiver obtained by attaching arrows from the framing node (labelled 0) to the node i of the original quiver with DSZ matrix Mat.";

FramedFI::usage="FramedFI[Nvec_] constructs a random FI parameter for a framed quiver with dimension vector {1,Nvec}, with first entry much larger than the other ones.";

BondFactor::usage="BondFactor[hMat_,i_,j_,z_] evaluates the bond factor \[CurlyPhi]^{i->j}(z), where hMat is a matrix whose (i, j)-entry is the list of heights of the arrows from node i to node j. The heights are in turn linear combinations of parameters h1, h2, h3";

ChargeFunction::usage="ChargeFunction[hMat_, fMat_, Crys_, i_, z_] constructs the charge function Phi^i_C(z) for the molten crystal C = Crys. The crystal is encoded in a list of {color, height} for each atom.";

AddToCrystal::usage="AddToCrystal[hMat_, fMat_, i_, Crys_] constructs the list of molten crystals obtained by attaching one atom of color i to the molten crystal Crys.";

GrowCrystalList::usage="GrowCrystalList[hMat_, fMat_, CrysList_] constructs the list of molten crystals obtained from the crystals in CrysList by attaching one additional atom of any color";

CrystalDim::usage="CrystalDim[r_, Crys_] computes the dimension vector for the crystal Crys, assuming that the colors can take values 1 up to r";

CrystalWeight::usage="CrystalWeight[hMat_, fMat_, actionWeight_, Crys_] computes the power of y associated to the molten crystal Crys using the C^* action given by the actionWeight. Give zero weight along h3 for action preserving the superpotential";

DirectedSign::usage="DirectedSign[actionWeight_, lambda_] computes the sign for an atom with weight lambda, with respect to the C^* action given by the actionWeight";

WeightScalarProduct::usage="WeightScalarProduct[mu_, lambda_] computes the scalar product between the two weights mu and lambda";

GeneralWeight::usage="GeneralWeight[hMat_,weight_,Nn_:10] tests whether the given weight is general relative to the height matrix hMat up to order Nn, meaning that the weight is not orthogonal to any non-zero linear combination of the (h1,h2 components of the) arrow heights with integer coefficients between 0 and Nn. If Nn is omitted, it is set to 10 by default.";

EulerNorm::usage="EulerNorm[hMat_, Nvec_] computes the Ringel-Tits norm of the dimension vector Nvec from the matrix of heights hMat";

PlotTiling::usage="PlotTiling[hMat_, Nn_, v_, Range_, Shor_, Perf_] produces a 2D plot of the brane tiling defined by the matrix hMat, by iterating the arrows Nn times, removing those which belong to the perfect matching Perf. v is a list of 2D vectors {v1,v2} determining the vector v=x1 v1+x2 v2 associated to an arrow with weight x1 h1 +x2 h2 +x3 h3. The plot range is set to Range, and arrows are shortened by Shor. If the argument Perf is omitted, all arrows are included";

PlotTiling3D::usage="PlotTiling3D[hMat_, Nn_, v_, Range_, Perf_] produces a 3D plot of the brane tiling defined by the matrix hMat, by iterating the arrows Nn times, removing those which belong to the perfect matching Perf. v is a list of 3D vectors {v1,v2,v3} determining the vector v=x1 v1+x2 v2+x3 v3 associated to an arrow with weight x1 h1 +x2 h2 +x3 h3. The plot range is set to Range. If the argument Perf is omitted, all arrows are included";

PlotToricFan::usage="PlotToricFan[Fan_] produces a 2D plot of the polygon with vertices listed in Fan";

ExternalPoints::usage="ExternalPoints[Fan_] lists in order the external points of Fan, corresponding to non-compact divisor. The result can be plotted using PlotToricFan";

ListPerfectMatchings::usage="ListPerfectMatchings[Wp_,Wm_] produces the list of cuts for the potential Wp-Wm; each term in the potential must be a sum of monomials in Phi[i,j,k] with unit coefficient, and each perfect matching is represented by a list of triplets {i,j,k}";

PerfectMatchingWeight::usage="PerfectMatchingWeight[Perf_,hMat_] gives the weight of the perfect matching Perf, given the height matrix hMat";

DimensionVectors::usage="DimensionVectors[hMat_,Cut_] gives an ordered list of the dimension vectors of each connected component of the quiver given by hMat cut by Cut.";

ShortestCycleWeight::usage="ShortestCycleWeight[hMat_,node_,Cut_,maxIters_] computes the weight of the shortest cycle starting from node, for the quiver whose height matrix is hMat, with the arrows from Cut removed. The algorithm stops after maxIters iterations. If Cut is omitted, no arrow is removed. If maxIters is omitted, the algorithm will stop after 10 iterations. If multiple cycles are equally long, the algorithm will choose one arbitrarily";

SideWeight::usage="SideWeight[hMat_,Wp_,Wm_,z_] or SideWeight[hMat_,Perfs_,z_] computes the weight lz associated to the side lying between the z and z+1 corners of the dual toric fan, for a quiver of height matrix hMat and potential Wp-Wm. The order of the dual toric fan corners is given by applying ExternalPoints to DualFan";

InternalSidePoints::usage="InternalSidePoints[unrefinedPoints_, side_] gives the number of internal points of the convex hull of unrefinedPoints along the side lying between the corners side and side+1, where the order of the corners is given by applying ExternalPoints on the corners. The points are counted without multiplicities.";

DualFan::usage="DualFan[hMat_,Wp_,Wm_] or DualFan[hMat_,Perfs_] produces the fan dual to the quiver with potential, described by its height matrix hMat and its potential Wp-Wm or its complete list of perfect matchings Perfs, normalized such that one point is at (0,0), one point is at (1,0), and the fan sits in the upper half-plane. ";

PlethysticExp::usage="PlethysticExp[f_,Nn_] computes the plethystic exponential of f, assuming that it is a function of x[i] and y only";

PlethysticLog::usage="PlethysticLog[f_,Nn_] computes the plethystic logarithm of f , assuming that it is a function of x[i] and y only";

ListKnownBraneTilings::usage ="ListKnownBraneTilings lists the names of known brane tilings. The data for each can be extracted from the global variable BraneTilingsData";

(* Coulomb branch localization *)

FindCollinearSolutions::usage="FindCollinearSolutions[Mat_,PMat_,RMat_,Cvec_,r_] numerically solves the deformed Denef equations with adjacency matrix Mat (perturbed to PMat), R-charges RMat, stability parameters Cvec and deformation parameter r = \[Pi] Im[z]/\[Beta]. The result is a list of solutions {{z[i] \[RightArrow] #}, \[Sigma]} where \[Sigma] is the sign of the Hessian around the corresponding solution.";

ListClusters::usage="ListClusters[ListPos_,r_] produces a list of lists (or clusters) of indices i such that, after sorting, consecutive positions ListPos[[i]] in each cluster are at distance less than Abs[r]; only clusters with more than one element are returned.";

CoulombIndexResidue::usage="CoulombIndexResidue[ListSol_,Mat_,RMat_,r_,y_] computes the contributions of each collinear solution in ListSol by evaluating the residues of the one-loop determinant of chiral fields at suitable poles.";

ExtendedCoulombIndex::usage="ExtendedCoulombIndex[Mat_,PMat_,RMat_,Cvec_,r_,y_] computes the index of an Abelian quiver with (or without) oriented loops by summing over solutions to deformed Denef equations, and computing the contribution of each by residue calculus. The result is a list of contributions associated to the various cluster shapes.";

CoulombBranchResidue::usage="CoulombBranchResidue[ListSol_,Mat_,RMat_,Nvec_,r_,y_] computes the index of a non-Abelian quiver with (or without) oriented loops by summing over solutions to deformed Denef equations, and computing the contribution of each by residue calculus. The result is a list of contributions associated to the various cluster shapes.";

CoulombBranchFormulaNum::usage="CoulombBranchFormulaNum[Mat_,PMat_,RMat_,Cvec_,Nvec_,r_,y_] computes the index of a non-Abelian quiver with (or without) oriented loops by summing over solutions to deformed Denef equations, and computing the contribution of each by residue calculus. The result is a list of contributions associated to the various cluster shapes. ";




(** Utilities **)

LinearToMultiplicativeWeight::usage = "LinearToMultiplicativeWeight[weight_, rules_] takes a weight in additive language and returns it in multiplicative language, where rules is a list of rules giving a dictionary between the additive formal variables and the multiplicative formal variables. The multiplicative constant formal variable is y'. ";

CanonicalPartitionForm::usage = "CanonicalPartitionForm[expr_, variables_, simplify_] returns the partition function expr in its canonical form, where variables is the number of different variables and where the optional parameter simplify (default True) says whether the coefficients should be fully simplified or not";

SeriesFromInvariants::usage = "SeriesFromInvariants[invariants_, simplify_] takes an association of (dimension vector -> invariant) and returns the associated partition function. Set simplify to False to avoid simplifying the invariants.";

SymmetryFactor::usage = "SymmetryFactor[pa_] gives 1/|Aut| where Aut is the subgroup of the permutation group leaving the list pa invariant ";

ListAllPartitions::usage = "ListAllPartitions[gam_] returns the list of unordered partitions of the positive integer vector gam as a sum of positive integer vectors "; 

ListAllPartitionsMult::usage = "ListAllPartitionsMult[gam_] returns the list of unordered partitions of the positive integer vector gam as a sum of positive integer vectors with multiplicities "; 

ListSubQuivers::usage = "ListSubQuivers[Nvec_] gives a list of all dimension vectors less or equal to Nvec ";

SimplifyOmSbasis::usage = "SimplifyOmSbasis[f_] replaces OmS[gam,y]->$QuiverOmSbasis (1 by default) when gam is a basis vector ";

SimplifyOmSmultbasis::usage = "SimplifyOmSmultbasis[f_] replaces OmS[gam,y]->0 if gam is a non-trivial multiple of a basis vector ";

SwapFugacity::usage = "SwapFugacity[f_] replaces any OmS[Nvec_,y^m_] in f by OmS[Nvec,y^m,t^m]";

DropFugacity::usage = "DropFugacity[f_] replaces any OmS[Nvec_,y_,t_] in f by OmS[Nvec,t]";

EvalCoulombH3::usage = "EvalCoulombH3[Mat_,f_] evaluates any 3-center CoulombH factor in f.";

TestNoLoop::usage = "TestNoLoop[Mat_,Li_] returns True if the quiver made from vectors in list Li has no oriented loop, i.e. its nodes can be ordered so that all arrows go in the same direction (True for two vectors or if $QuiverNoLoop=True; False for a single vector, or if $QuiverTestLoop=False or $QuiverOmSbasis=0) ";

TestNoFullLoop::usage = "TestNoFullLoop[Mat_,Li_] tests if the quiver made from vectors in list Li has no loop going through all nodes ";

CoulombHNoLoopToZero::usage = "CoulombHNoLoopToZero[Mat_,f_] sets to zero any CoulombH factor in f corresponding to non-scaling subquivers. Returns f if $QuiverTestLoop=False.";

OmTNoLoopToZero::usage = "OmTNoLoopToZero[Mat_,f_] sets to zero any OmT in f corresponding to non-scaling subquivers (except basis vectors). Returns f if $QuiverTestLoop=False.";

OmSNoLoopToZero::usage = "OmSNoLoopToZero[Mat_,f_] sets to zero any OmS in f corresponding to non-scaling subquivers (except basis vectors). Returns f if $QuiverTestLoop=False.";

OmAttNoLoopToZero::usage = "OmAttNoLoopToZero[Mat_,f_] sets to zero any OmAtt in f corresponding to non-scaling subquivers (except basis vectors). Returns f if $QuiverTestLoop=False.";

OmTToOmS::usage="OmTToOmS[f_] expands any OmT in f into sums of products of CoulombH and OmS factors ";

SubDSZ::usage = "SubDSZ[Mat_,PMat_,Cvec_,Li_] gives the DSZ matrix, perturbed DSZ matrix and FI parameters of the subquiver made of vectors in list Li ";

AbelianSubQuiver::usage = "AbelianSubQuiver[Mat_,RMat_,Cvec_,Nvec_,perm_] gives the DSZ matrix, R-charge matrix and FI parameters of the subquiver associated to the list of permutations perm";

MinimalModif::usage = "MinimalModif[f_] returns the symmetric Laurent polynomial which coincides with the Laurent expansion of the symmetric rational function f at y=0, up to strictly positive powers of y. Here symmetric means invariant under y->1/y.";

MinimalModifFast::usage = "MinimalModifFast[f_] returns the symmetric Laurent polynomial which coincides with the Laurent expansion of the symmetric rational function f at y=0, up to strictly positive powers of y. This assumes that the order of the pole at y=0 is manifest.";

OmToOmb::usage = "OmToOmb[f_] expresses any Om[gam,y] in f in terms of Omb[gam,y]";

OmbToOm::usage = "OmbToOm[f_] expresses any Omb[gam,y] in f in terms of Om[gam,y]";

OmAttToOmAttb::usage = "OmAttToOmAttb[f_] expresses any OmAtt[gam,y] in f in terms of OmAttb[gam,y]";

OmAttbToOmAtt::usage = "OmAttbToOmAtt[f_] expresses any OmAttb[gam,y] in f in terms of OmAtt[gam,y]";

StackInvariantToOmb::usage = "StackInvariantToOmb[gam_,y_] expresses the stack invariant GHiggs[gam,y] in terms of sums of products of Omb; Coincides with Omb[gam,y] if charge vector is primitive ";

HiggsGToOmb::usage = "HiggsGToOmb[f_] expresses any HiggsG[gam,y] in f in terms of Omb[gam',y] with gam' multiples of gam/GCD[gam]; HiggsGToOmb[Cvec_,f_] includes all charges gam' with the same phase as gam for FI parameters Cvec";

OmbToHiggsG::usage = "OmbToHiggsG[f_] expresses any Omb[gam,y] in f in terms of HiggsG[gam',y] with gam' multiples of gam/GCD[gam]; OmbToHiggsG[Cvec_,f_] includes all charges gam' with the same phase as gam for FI parameters Cvec";

EvalHiggsg::usage = "EvalHiggsg[Mat_,Cvec_,f_] evaluates any Higgsg[Li,y] appearing in f using Reineke's formula for Abelian quivers ";

EvalHiggsG::usage = "EvalHiggsG[Mat_,Cvec_,f_] evaluates any HiggsG[gam,y] appearing in f using Reineke's formula ";

EvalHiggsGGen::usage = "EvalHiggsGGen[Mat_,Cvec_,f_] evaluates any HiggsG[gam,y] appearing in f using StackInvariantGen ";

CoulombHSubQuivers::usage = "CoulombHSubQuivers[Mat_,PMat_,Nvec_,y_] computes all CoulombH factors for dimension vector strictly less than Nvec ";

RandomCvec::usage = "RandomCvec[gam_] is obsolete, use RandomFI instead";

RandomFI::usage = "RandomFI[gam_] generates a random set of FI parameters Cvec satisfying Cvec.gam=0, with entries of the form (random integer between -1000 and 1000)/$QuiverPerturb1 (except one entry fixed by Cvec.gam=0)";


UnitStepWarn::usage = "UnitStepWarn[x_] gives 1 for x>0, 0 for x<0, and prints a warning and returns 1/2 for x=0";

AttractorFI::usage = "AttractorFI[Mat_,Nvec_] gives the attractor stability condition";

FIFromZ::usage = "FIFromZ[Nvec_,Zvec_] computes the FI parameters from dimension vector Nvec and central charge vector Zvec ";

QuiverPlot::usage = "QuiverPlot[Mat_] displays the quiver with DSZ matrix Mat (obsolete, use PlotQuiver instead)";

PlotQuiver::usage = "PlotQuiver[Mat_] displays the quiver with DSZ matrix or height matrix Mat ";

DisplayArrowMatrix::usage = "DisplayArrowMatrix[hMat_] displays the number of arrows in the quiver with height matrix hMat in a matrix format";

HirzebruchR::usage = "HirzebruchR[J_,v_] is the function R_v(J) entering in the Hirzebruch-Riemann-Roch formula ";

GrassmannianPoincare::usage = "GrassmannianPoincare[k_,n_,y_] gives the Poincar\[EAcute] polynomial of the Grassmannian G(k,n)";

CyclicQuiverOmS::usage = "CyclicQuiverOmS[Vec_,t_] computes the single-centered degeneracy associated to a cyclic quiver with Vec arrows (assuming Vec[[i]]>0)";

CyclicQuiverOmAtt::usage = "CyclicQuiverOmAtt[Vec_,y_] computes the refined attractor index of a cyclic quiver with Vec arrows (assuming Vec[[i]]>0)";

CyclicQuiverOmAttUnrefined::usage = "CyclicQuiverOmAttUnrefined[Vec_] computes the unrefined attractor index to a cyclic quiver with Vec arrows (assuming Vec[[i]]>0)";

CyclicQuiverTrivialStacky::usage = "CyclicQuiverTrivialStacky[Vec_,y_] gives the stacky invariant associated to a cyclic quiver with Vec arrows (assuming Vec[[i]]>0)";

CyclicQuiverDSZ::usage = "CyclicQuiverDSZ[Vec_] constructs the DSZ matrix for a cyclic quiver with Vec[[i]] arrows from node i to node i+1";

DerangementIndex::usage="DerangementIndex[Vec_,y_] computes the number of derangements of a set of Vec[i] objects of color i, weighted by y^(n_+-n_-) where n_+/n_- are the number of objects which are displaced forward/backward with respect to standard ordering";


SubVectors::usage = "SubVectors[Nvec_] gives a list of dimension vectors less or equal to Nvec (including the zero vector and Nvec)";

ListLoopRCharges::usage = "ListLoopRCharges[Mat_,RMat_] computes the R-charge of the primitive loops in a quiver with DSZ matrix Mat ";

RandomDSZWithNoLoop::usage = "RandomDSZWithNoLoop[n_,m_] generates a random antisymmetric nxn matrix with off-diagonal entries at most 2m in absolute value (difference of two random integers in [-m,m]), ensuring that the quiver has no oriented loop ";

RandomDSZWithLoop::usage = "RandomDSZWithLoop[n_,m_] generates a random antisymmetric nxn matrix with off-diagonal entries at most 2m in absolute value (difference of two random integers in [-m,m]), ensuring that the quiver has one oriented loop or more ";

TestMultipleBasisVector::usage = "TestMultipleBasisVector[Li_] gives True if all elements of Li are multiples of basis vectors";
PartitionToInvervals::usage="PartitionToInvervals[pa_] turns an integer partition pa of length l into the list of partial sums {0,a_1,...,a_l} with 0<a_1<...<a_l";

DSZProd::usage="DSZProd[Mat_,Nvec1_,Nvec2_] computes the inner product Sum[Nvec1[[i]]Nvec2[[j]]Mat[[i,j]],{i,j}]";

DSZkappa::usage = "DSZkappa[m_,y_] returns (y^m-y^(-m))/(y-1/y)";

BinarySplits::usage="BinarySplits[Nvec_] gives the first half (in lexicographic order) of the list of non-zero dimension vectors strictly less than Nvec, hence one vector from each pair {gam,Nvec-gam}";

ToPrimitive::usage="ToPrimitive[Nvec_] gives {gam,d} where d=GCD[Nvec] and gam=Nvec/d";

CodeToLabeledTreeAlt::usage = "CodeToLabeledTreeAlt[li_] constructs the labelled tree with Prufer code li";

ReduceDSZMatrix::usage="ReduceDSZMatrix[Mat_,Li_] returns the matrix obtained from Mat by setting  Mat[[i, j]] = Mat[[j, i]] = 0 for all elements {i, j} in Li. If i = j, then the i-th row and column of Mat are set to 0.";

HiggsedDSZ::usage="HiggsedDSZ[Mat_,i_,j_] constructs the DSZ matrix of the quiver obtained from the quiver with DSZ matrix Mat by merging the node j with the node i";

ConnectedQuiverQ::usage="ConnectedQuiverQ[Mat_,Nvec_] returns True if the restriction of the quiver with DSZ matrix Mat to the nodes where Nvec has non-trivial support is connected";

HeightMatrixToDSZ::usage="HeightMatrixToDSZ[hMat_] computes the DSZ matrix (skew-symmetrized Euler form) from the matrix of heights";

HeightMatrixFromPotential::usage="HeightMatrixFromPotential[Wp_,Wm_,{i1_,j1_,k1_},{i2_,j2_,k2_}] constructs the matrix of heights such that the arrow Phi[i1,j1,k1] has height h1, the arrow Phi[i2,j2,k2] has height h2 and all monomials in the potential W=Wp-Wm have height h3";

QuiverMultiplierMat::usage="QuiverMultiplierMat[i_,j_] gives the multiplier to be applied to the (i,j) entry of the DSZ matrix, constructed from $QuiverMultiplier";
 



(** Error messages **)

Potential::sign="The potential given possesses a minus sign that shouldn't be present or uses commutative multiplication.";
Potential::duplicate="The potential given possesses duplicate or cancelling terms.";
Potential::numberOfTerms="The number of terms in the potentials do not match !";

HeightMatrixFromPotential::arrowIndices="The indices of the arrows passed in argument are ill-defined.";

UnitStepWarn::zero = "UnitStep with vanishing argument, evaluates to 1/2";

PerfectMatching::incoherentWeight="There is an incoherence in the perfect matching or the height matrix, resulting in the inability to define a proper weight.";

ShortestCycleWeight::noCycle="There is no cycle in the possibly cut quiver and starting from the given node.";

ToricFan::CornerIndexLimit="The toric fan doesn't have enough sides/corners. The index given is too high.";
ToricFan::Degenerate="The perfect matchings do not span a two-dimensional toric diagram.";
ToricFan::MissingArrow="This arrow does not come from two connected sides of the toric fan, and is not associated to a corner of the toric fan.";

Weight::NotGeneral="The chosen weight is not general enough. There exists some weight orthogonal to it.";

JKResidue::SumRegular="Eta is not sum-regular";
JKResidue::UnknownMode="The invariant chosen is not known. It should be either 'Euler', 'ChiY' or 'Elliptic'.";

Begin["`Private`"]

$QuiverPerturb1=50;
$QuiverPerturb2=50*50*1000; 
$QuiverPrecision=0;
$QuiverNoLoop=False;
$QuiverTestLoop=True;
$QuiverVerbose=True;
$QuiverMultiplier=1;
$QuiverMultiplierAssumption={};
$QuiverDisplayCoulombH=False;
$QuiverRecursion=1;
$QuiverOmSbasis=1;
$QuiverMutationMult=1;
$QuiverCoulombOpt=1;
$QuiverFlowTreeOpt=3;
$QuiverNoVM=False;
$QuiverTrig=False;
$QuiverMaxPower=0;
$QuiverOnlyMultipleBasisVector=False;
$QuiverFlowTreeMethod=True;
$QuiverDisplayCrystal=False;
$QuiverVertexLabels={};



(* ::Section:: *)
(*Coulomb index *)


(* compute incidence matrix and FI terms for collapsed configuration *)
MatRedC[Mat_,Cvec_,li_]:=Module[{li2=Select[li,Length[#]>0&]},
	{Table[Sum[Mat[[li2[[i,k]],li2[[j,l]]]],{k,Length[li2[[i]]]},{l,Length[li2[[j]]]}],
		{i,Length[li2]},{j,Length[li2]}],
	 Table[Sum[Cvec[[li2[[i,k]]]],{k,Length[li2[[i]]]}],{i,Length[li2]}]
}];

MatRed[Mat_,li_]:=Module[{li2=Select[li,Length[#]>0&]},
	Table[Sum[Mat[[li2[[i,k]],li2[[j,l]]]],{k,Length[li2[[i]]]},{l,Length[li2[[j]]]}],
	{i,Length[li2]},{j,Length[li2]}]];

(* lambda deformation for computing F *)
Matlambda[Mat_,l_]:=Table[If[Abs[i-j]>1,l Mat[[i,j]],Mat[[i,j]]],{i,Length[Mat]},{j,Length[Mat]}];

(* mu deformation for computing G *)
Matmu[Mat_,mu_]:=Table[
   Which[
  i==Length[Mat],mu Mat[[i,j]],
  j==Length[Mat], mu Mat[[i,j]],
  (i==Length[Mat]-3)&&(j==Length[Mat]-1),
      Mat[[i,j]]+(1-mu) Sum[Mat[[k,Length[Mat]]],{k,Length[Mat]-1}],
  (i==Length[Mat]-1)&&(j==Length[Mat]-3),
      Mat[[i,j]]-(1-mu) Sum[Mat[[k,Length[Mat]]],{k,Length[Mat]-1}],
  True, Mat[[i,j]]],{i,Length[Mat]},{j,Length[Mat]}];
 
(* lambda for computing F new *)
 la[Mat_, k_] := (-Sum[
                       Sum[Mat[[s, j]], {j, s + 1, Length[Mat]-1}], {s, k + 1,
                           Length[Mat] - 2}]/
                  Sum[Mat[[s, Length[Mat]]], {s, k + 1,
    Length[Mat] -1}]);

 (* new FI for computing F new *)
 CNewF[Cvec_, k_] := Flatten[{Take[Cvec, {1, k}], Sum[Cvec[[i]], {i, k+1, Length[Cvec]}]}];
 
 (* deformed DSZ matrix for F for computing F new *)
 MNewF[Mat_, k_] :=
 Flatten[{Table[Flatten[{Take[Mat, {i, i}, {1, k}],
    Sum[Mat[[i, j]], {j, k + 1, Length[Mat] - 1}] +
    Mat[[i, Length[Mat]]] la[Mat,k] }], {i, 1, k}],
    {Flatten[{Table[-(Sum[Mat[[i, j]], {j, k + 1, Length[Mat] - 1}]
                      + Mat[[i, Length[Mat]]] la[Mat,k]), {i,1,k}], 0}]}}, 1];
 
(* deformed DSZ matrix for G for computing F new *)
 
 MNewG[Mat_, k_] :=
 Flatten[{Table[Flatten[{Take[Mat, {i, i}, {k+1, Length[Mat]-1}],
    la[Mat,k] Mat[[i, Length[Mat]]]}], {i, k+1, Length[Mat]-1}],
    {Flatten[{Table[-(la[Mat,k] Mat[[i, Length[Mat]]]), {i,k+1, Length[Mat]-1}], 0}]}}, 1];
 
 
 


CoulombIndex[Mat_,PMat_,Cvec_,y_]:=Module[{m,ListPerm,i,j,k,RMat,RCvec},
	m=Length[Cvec];
	If[$QuiverVerbose,
		If[Max[Flatten[PMat-Mat]]>1/2,Print["CoulombIndex: PMat is not close to Mat !"]];
        If[Abs[Plus@@Cvec]>$QuiverPrecision,Print["CoulombIndex: CVec does not sum to zero !"]];
	];
	ListPerm=Permutations[Range[m]];
    Do[ If[Abs[Sum[Cvec[[ListPerm[[j,i]]]],{i,k}]]<=$QuiverPrecision, 
           If[Abs[Sum[Mat[[ListPerm[[j,i1]],ListPerm[[j,i2]]]],
                {i1,k},{i2,k+1,m}]]>$QuiverPrecision,
               Print["CoulombIndex: FI sit on wall of marginal stability"];Break[]];
          ],{k,1,IntegerPart[m/2]},{j,Length[ListPerm]}
    ];
	(* RMat is a further eps_ 2 perturbation *)
	RMat=Table[Random[Integer,{1,100000}],{i,m},{j,m}];
	RMat=1/100000/$QuiverPerturb2 Table[Which[i<j,RMat[[i,j]],i>j,-RMat[[j,i]],i==j,0],{i,m},{j,m}];
	RCvec=1/1000/$QuiverPerturb2 Table[Random[Integer,{1,1000}],{i,m}];
	RCvec[[m]]=-Sum[RCvec[[i]],{i,m-1}];
	If[$QuiverVerbose,PrintTemporary["CoulombIndex: evaluating for ",m," centers"]];
	(y-1/y)^(1-m) (-1)^(Sum[QuiverMultiplierMat[i,j] Mat[[i,j]],{i,Length[Cvec]},{j,i+1,m}]+m-1)
	   Sum[y^( Sum[QuiverMultiplierMat[ListPerm[[k,i]],ListPerm[[k,j]]] Mat[[ListPerm[[k,i]],ListPerm[[k,j]]]],{i,m},{j,i+1,m}])
		CoulombF[Table[PMat[[ListPerm[[k,i]],ListPerm[[k,j]]]]+
					   RMat[[ListPerm[[k,i]],ListPerm[[k,j]]]],{i,m},{j,m}],
                 Table[Cvec[[ListPerm[[k,i]]]]+RCvec[[ListPerm[[k,i]]]],{i,m}]],
       {k,Length[ListPerm]}]
];

(* induction rule for F *)
CoulombF[Mat_,Cvec_]:= Which[
$QuiverRecursion==0,
Module[{m=Length[Mat]},
  If[$QuiverVerbose,
    If[Length[Cvec]!=m,Print["CoulombF: Length of DSZ matrix and FI vector do not match !"]];
    If[Max[Abs[Flatten[Mat+Transpose[Mat]]]]>$QuiverPrecision,
		Print["CoulombF: DSZ matrix is not antisymmetric !"]];
    If[Abs[Plus@@Cvec]>$QuiverPrecision,
		Print["CoulombF: FI terms do not sum up to zero !"]];
    If[Min[Table[If[l-k+1<Length[Cvec],Abs[Sum[Cvec[[i]],{i,k,l}]],1],
			{k,1,m},{l,k,m}]]<=$QuiverPrecision,
		Print["CoulombF: FI sit on wall of marginal stability"]];
    If[Min[Table[Abs[Mat[[i,i+1]]],{i,m-1}]]<=$QuiverPrecision,
		Print["CoulombF: Some alpha(i,i+1) vanishes !"]];
    If[Min[Table[Min[Abs[Sum[Mat[[i,i+1]],{i,k,l-1}]],Abs[Sum[Mat[[i,j]],{i,k,l-1},{j,i+1,l}]]],
			{k,1,m},{l,k+1,m}]]<=$QuiverPrecision,
		Print["CoulombF: Unstable starting point"]];
  ];
  Which[
	Length[Mat]>1,
		Product[UnitStepWarn[Mat[[i,i+1]]Sum[Cvec[[j]],{j,1,i}]]
			(-1)^(UnitStepWarn[-Mat[[i,i+1]]]),{i,m-1}]
		+If[$QuiverNoLoop,0, 
           Sum[
			If[Sum[Mat[[i,j]],{i,k,l-2},{j,i+2,l}]!=0,
			Module[{lambda=-Sum[Mat[[i,i+1]],{i,k,l-1}]/Sum[Mat[[i,j]],{i,k,l-2},{j,i+2,l}]},
			    Apply[CoulombF,MatRedC[Matlambda[Mat,lambda],Cvec,
                    Flatten[{Table[{i},{i,k-1}],{Table[i,{i,k,l}]},Table[{i},{i,l+1,m}]},1]]] 
				CoulombG[Take[Matlambda[Mat,lambda],{k,l},{k,l}]]
				UnitStepWarn[-Sum[Mat[[i,i+1]],{i,k,l-1}]Sum[Mat[[i,j]],{i,k,l-1},{j,i+1,l}]]
				(-1)^(1+UnitStepWarn[Sum[Mat[[i,j]],{i,k,l-2},{j,i+2,l}]])],0]
		     ,{k,1,m-1},{l,k+2,m}]
		 ],
	Length[Mat]==1,1
]],
$QuiverRecursion==1,
        Module[{m=Length[Mat]},
    If[$QuiverVerbose,
    If[Length[Cvec]!=m,Print["CoulombF: Length of DSZ matrix and FI vector do not match !"]];
       If[Max[Abs[Flatten[Mat+Transpose[Mat]]]]>$QuiverPrecision,
        Print["CoulombF: DSZ matrix is not antisymmetric !"]];
     If[Abs[Plus@@Cvec]>$QuiverPrecision,
    Print["CoulombF: FI terms do not sum up to zero !"]];
    If[Min[Table[If[l-k+1<Length[Cvec],Abs[Sum[Cvec[[i]],{i,k,l}]],1],
            {k,1,m},{l,k,m}]]<=$QuiverPrecision,
    Print["CoulombF: FI sit on wall of marginal stability"]];
    If[Min[Table[Abs[Sum[Mat[[i,m]],{i,k,m-1}]],
            {k,1,m-1}]]<=$QuiverPrecision,
    Print["CoulombF: Unstable starting point"]]
    If[Min[Table[Min[Abs[Sum[Mat[[i,i+1]],{i,k,l-1}]],Abs[Sum[Mat[[i,j]],{i,k,l-1},{j,i+1,l}]]],
        {k,1,m},{l,k+1,m}]]<=$QuiverPrecision,
  Print["CoulombF: Unstable starting point"]];
                                       ];
    Which[
    Length[Mat]>1,
    UnitStepWarn[-Mat[[m-1,m]] Cvec[[m]]]
    (-1)^(UnitStepWarn[-Mat[[m-1,m]]])
    CoulombF[Take[Mat, {1, m-1}, {1, m-1}], Flatten[{Take[Cvec, {1,m-2}],
            Cvec[[m-1]]+ Cvec[[m]]}]]
        +If[$QuiverNoLoop,0,
        Sum[CoulombF[MNewF[Mat,k], CNewF[Cvec,k]] CoulombG[MNewG[Mat,k]]
        UnitStepWarn[-Sum[Sum[Mat[[i,j]],{j, i+1,m}], {i,k+1,m-1}]     
        Sum[Sum[Mat[[i,j]],{j, i+1,m-1}], {i,k+1,m-2}] ]
    (-1)^(UnitStepWarn[- Sum[Mat[[i,m]], {i,k+1,m-1}]]), {k, 0, m-3}]
 ],
        Length[Mat]==1,1
]]];

(* induction rule for G *)
CoulombG[Mat_]:=Module[{m=Length[Mat]},
  If[$QuiverVerbose,
    If[$QuiverNoLoop,Print["CoulombG: should not be called since no loop assumed !"]];
    If[m<2, Print["CoulombG: requires at least 2 centers !"]];
    If[Max[Abs[Flatten[Mat+Transpose[Mat]]]]>$QuiverPrecision,
		Print["CoulombG: DSZ matrix is not antisymmetric !"]];
    If[(m>2) && (Min[Table[Abs[Mat[[i,j]]],{i,m},{j,i+1,m}]]<=$QuiverPrecision),
		Print["CoulombG: Beware, some alpha(i,j) vanishes !"]];
    If[Abs[Sum[Mat[[i,j]],{i,m},{j,i+1,m}]]>$QuiverPrecision,
		Print["CoulombG: Total angular momentum does not vanish !"]];
  ];
  Which[m>3, Plus@@{
(* value at mu=0 *)
	(-1)^(1+UnitStepWarn[Mat[[m-1,m]]]) UnitStepWarn[-Mat[[m-1,m]] Sum[Mat[[i,m]],{i,m-1}]]
	CoulombG[Take[Matmu[Mat,0],{1,m-1},{1,m-1}]],
(* type 1 contribution: (m-2,m-1,m) form scaling subset *)
	Module[{mu1=-Mat[[m-2,m-1]]/(Mat[[m-2,m]]+Mat[[m-1,m]])},
	CoulombG[MatRed[Matmu[Mat,mu1],Flatten[{Table[{i},{i,m-3}],{Table[i,{i,m-2,m}]}},1]]] 
    CoulombG[Take[Matmu[Mat,mu1],{m-2,m},{m-2,m}]]
    (-1)^(1+UnitStepWarn[Mat[[m-2,m]]+Mat[[m-1,m]]]) 
    UnitStepWarn[-(Mat[[m-2,m-1]]+Mat[[m-1,m]]+Mat[[m-2,m]])Mat[[m-2,m-1]]]],
(* type 2 contribution, k=2: (2,...m-3) form scaling subset *)
	If[m>4, 
      Module[{mu2=(Sum[Mat[[i,j]],{i,2,m-1},{j,i+1,m-1}]+Sum[Mat[[i,m]],{i,m-1}])/Mat[[1,m]]},
      UnitStepWarn[-Sum[Mat[[i,j]],{i,2,m-1},{j,i+1,m}]
        (Sum[Mat[[i,j]],{i,2,m-1},{j,i+1,m-1}]+Sum[Mat[[i,m]],{i,m-1}])]
      (-1)^(1+UnitStepWarn[-Mat[[1,m]]])
      CoulombG[Take[Matmu[Mat,mu2],{2,m},{2,m}]]]
    ,0],
(* type 2 contributions, k>2 *)
	Sum[Module[{mu2=(Sum[Mat[[i,j]],{i,k,m-1},{j,i+1,m-1}]+Sum[Mat[[i,m]],{i,m-1}])/Sum[Mat[[i,m]],{i,k-1}]},
      CoulombG[MatRed[Matmu[Mat,mu2],Flatten[{Table[{i},{i,k-1}],{Table[i,{i,k,m}]}},1]]] 
      CoulombG[Take[Matmu[Mat,mu2],{k,m},{k,m}]]
	  (-1)^(1+UnitStepWarn[-Sum[Mat[[i,m]],{i,k-1}]]) 
	  UnitStepWarn[-(Sum[Mat[[i,j]],{i,k,m-1},{j,i+1,m}])
		(Sum[Mat[[i,j]],{i,k,m-1},{j,i+1,m-1}]+Sum[Mat[[i,m]],{i,m-1}])]],{k,3,m-3}],
(* type 3 contributions *)
	Sum[Module[{mu3=(Sum[Mat[[i,j]],{i,k,m-1},{j,i+1,m-1}]+Sum[Mat[[i,m]],{i,m-1}])/Sum[Mat[[i,m]],{i,m-1}]},
      CoulombG[MatRed[Matmu[Mat,mu3],Flatten[{Table[{i},{i,k-1}],{Table[i,{i,k,m-1}]},{{m}}},1]]]
      CoulombG[Take[Matmu[Mat,mu3],{k,m-1},{k,m-1}]]
      (-1)^(1+UnitStepWarn[-Sum[Mat[[i,m]],{i,m-1}]]) 
      UnitStepWarn[-(Sum[Mat[[i,j]],{i,k,m-1},{j,i+1,m-1}])
     (Sum[Mat[[i,j]],{i,k,m-1},{j,i+1,m-1}]+Sum[Mat[[i,m]],{i,m-1}])]],{k,2,m-3}]
},
(* initialize recursion for 3 or less centers *)
m==3,UnitStepWarn[Mat[[1,2]]Mat[[2,3]]](-1)^(1+UnitStepWarn[Mat[[1,2]]]),
m==2,1 (* this allows to get type 1, m=4 or type 2, k=2 contributions *) ,
m==1,1 (* this case should never arise *)
]];

(* optimized routines *)
MatRedOpt[Mat_,k_]:=Module[{m=Length[Mat],Matdef=Take[Mat,{1,k},{1,k}],i=1},
Do[Matdef[[i,k]]=Sum[Mat[[i,j]],{j,k,m}];
    Matdef[[k,i]]=- Matdef[[i,k]];,{i,k-1}];
Matdef];

MatRedOpt2[Mat_,k_]:=Module[{m=Length[Mat],Matdef=Take[Mat,{1,k+1},{1,k+1}],i=1},
Do[Matdef[[i,k]]=Sum[Mat[[i,j]],{j,k,m-1}];
    Matdef[[i,k+1]]=Mat[[i,m]];
    Matdef[[k,i]]=- Matdef[[i,k]];
    Matdef[[k+1,i]]=- Matdef[[i,k+1]];,{i,k-1}];
      Matdef[[k,k+1]]=Sum[Mat[[i,m]],{i,k,m-1}];
      Matdef[[k+1,k]]=-Matdef[[k,k+1]];
Matdef];

MatmuOpt[Mat_,mu_]:=Module[{m,Matdef},
m=Length[Mat];
If[m<=1,Print["MatmuOpt: rank <=1"]];
Matdef=Mat;
Do[Matdef[[i,m]]=mu Matdef[[i,m]];Matdef[[m,i]]=mu Matdef[[m,i]];,{i,m}];
Matdef[[m-3,m-1]]=Mat[[m-3,m-1]]+(1-mu) Sum[Mat[[k,Length[Mat]]],{k,Length[Mat]-1}];
Matdef[[m-1,m-3]]=-Matdef[[m-3,m-1]];
Matdef];

MNewFOpt[Mat_, k_] :=Module[{la},
If[Length[Mat]<=1,Print["MNewFOpt: rank <=1"]];
If[Length[k]>0,Print["MNewFOpt: rank k > 0"]];
la=(-Sum[
                       Sum[Mat[[s, j]], {j, s + 1, Length[Mat]-1}], {s, k + 1,
                           Length[Mat] - 2}]/
                 Sum[Mat[[s, Length[Mat]]], {s, k + 1, Length[Mat] -1}]);
    Flatten[{Table[Flatten[{Take[Mat, {i, i}, {1, k}],
    Sum[Mat[[i, j]], {j, k + 1, Length[Mat] - 1}]+
    Mat[[i, Length[Mat]]] la }], {i, 1, k}],
    {Flatten[{Table[-Sum[Mat[[i, j]], {j, k + 1, Length[Mat] - 1}]
                      - Mat[[i, Length[Mat]]] la, {i,1,k}], 0}]}}, 1]];

MNewGOpt[Mat_, k_] :=Module[{la},
If[Length[Mat]<=1,Print["MNewGOpt: rank <=1"]];
If[Length[k]>0,Print["MNewGOpt: rank k > 0"]];
la=(-Sum[
                       Sum[Mat[[s, j]], {j, s + 1, Length[Mat]-1}], {s, k + 1,
                           Length[Mat] - 2}]/
                 Sum[Mat[[s, Length[Mat]]], {s, k + 1,
    Length[Mat] -1}]);
    Flatten[{Table[Flatten[{Take[Mat, {i, i}, {k+1, Length[Mat]-1}],
    la  Mat[[i, Length[Mat]]]}], {i, k+1, Length[Mat]-1}],
   {Flatten[{Table[-(la Mat[[i, Length[Mat]]]), {i,k+1, Length[Mat]-1}], 0}]}}, 1]];

CoulombIndexOpt[Mat_,PMat_,Cvec_,y_]:=Module[{m,ListPerm,i,j,k,RMat,RCvec},
	m=Length[Cvec];
	If[$QuiverVerbose,
		If[Max[Flatten[PMat-Mat]]>1/2,Print["CoulombIndexOpt: PMat is not close to Mat !"]];
        If[Abs[Plus@@Cvec]>$QuiverPrecision,Print["CoulombIndexOpt: CVec does not sum to zero !"]];
	];
	ListPerm=Permutations[Range[m]];
    Do[ If[Abs[Sum[Cvec[[ListPerm[[j,i]]]],{i,k}]]<=$QuiverPrecision, 
           If[Abs[Sum[Mat[[ListPerm[[j,i1]],ListPerm[[j,i2]]]],
                {i1,k},{i2,k+1,m}]]>$QuiverPrecision,
               Print["CoulombIndex: FI sit on wall of marginal stability"];Break[]];
          ],{k,1,IntegerPart[m/2]},{j,Length[ListPerm]}
    ];
	(* RMat is a further eps_ 2 perturbation *)
	RMat=Table[Random[Integer,{1,100000}],{i,m},{j,m}];	
	RMat=1/100000/$QuiverPerturb2 Table[Which[i<j,RMat[[i,j]],i>j,-RMat[[j,i]],i==j,0],{i,m},{j,m}];
	RCvec=1/1000/$QuiverPerturb2 Table[Random[Integer,{1,1000}],{i,m}];
	RCvec[[m]]=-Sum[RCvec[[i]],{i,m-1}];
	If[$QuiverVerbose && m>5,PrintTemporary["CoulombIndexOpt: evaluating for ",m," centers"]];
	(y-1/y)^(1-m) (-1)^(Sum[QuiverMultiplierMat[i,j] Mat[[i,j]],{i,Length[Cvec]},{j,i+1,m}]+m-1)	   
	Sum[y^(Sum[QuiverMultiplierMat[ListPerm[[k,i]],ListPerm[[k,j]]] Mat[[ListPerm[[k,i]],ListPerm[[k,j]]]],{i,m},{j,i+1,m}])
		CoulombFOpt[Table[PMat[[ListPerm[[k,i]],ListPerm[[k,j]]]]+
					   RMat[[ListPerm[[k,i]],ListPerm[[k,j]]]],{i,m},{j,m}],
                 Table[Cvec[[ListPerm[[k,i]]]]+RCvec[[ListPerm[[k,i]]]],{i,m}]],
       {k,Length[ListPerm]}]
];

(* induction rule for F, improved *)
CoulombFOpt[Mat_,Cvec_]:=
        Module[{m=Length[Mat]},
  If[m>1,
    If[Mat[[m-1,m]] Cvec[[m]]<0,  If[Mat[[m-1,m]]>0,1,-1]
    CoulombFOpt[Take[Mat, {1, m-1}, {1, m-1}], Flatten[{Take[Cvec, {1,m-2}],
            Cvec[[m-1]]+ Cvec[[m]]}]],0]
        +If[$QuiverNoLoop,0,
        Sum[
        If[-Sum[Sum[Mat[[i,j]],{j, i+1,m}], {i,k+1,m-1}] 
            Sum[Sum[Mat[[i,j]],{j, i+1,m-1}], {i,k+1,m-2}] >0,
          If[Sum[Mat[[i,m]], {i,k+1,m-1}]>0,
          CoulombFOpt[MNewFOpt[Mat,k], CNewF[Cvec,k]] CoulombGOpt[MNewGOpt[Mat,k]],
          -CoulombFOpt[MNewFOpt[Mat,k], CNewF[Cvec,k]] CoulombGOpt[MNewGOpt[Mat,k]]
          ],
        If[-Sum[Sum[Mat[[i,j]],{j, i+1,m}], {i,k+1,m-1}] 
            Sum[Sum[Mat[[i,j]],{j, i+1,m-1}], {i,k+1,m-2}]==0,
          If[$QuiverVerbose, Message[UnitStepWarn::zero]]
          If[Sum[Mat[[i,m]], {i,k+1,m-1}]>0,
          1/2 CoulombFOpt[MNewFOpt[Mat,k], CNewF[Cvec,k]] CoulombGOpt[MNewGOpt[Mat,k]],
          -1/2 CoulombFOpt[MNewFOpt[Mat,k], CNewF[Cvec,k]] CoulombGOpt[MNewGOpt[Mat,k]]
          ]
        ,0]], 
        {k, 0, m-3}]],
 If[m==1,1,0]
]];

(* induction rule for G *)
CoulombGOpt[Mat_]:=Module[{m=Length[Mat],g=0.,mu1,mu2,i=1,j=1,k=1},
If[m==3,If[Mat[[1,2]]Mat[[2,3]]>0,If[Mat[[1,2]]>0,g=1,g=-1],g=0],If[m==2,g=1,
If[m==1, g=1,
If[ m>3,
mu1=-Mat[[m-2,m-1]]/(Mat[[m-2,m]]+Mat[[m-1,m]]);
mu2=(Sum[Mat[[i,j]],{i,2,m-2},{j,i+1,m-1}]+Sum[Mat[[i,m]],{i,m-1}])/Mat[[1,m]];
g=(* value at mu=0 *)Plus@@{
   If[Mat[[m-1,m]]Sum[Mat[[i,m]],{i,m-1}]<0,
     If[Mat[[m-1,m]]>0,
       CoulombGOpt[Take[MatmuOpt[Mat,0],{1,m-1},{1,m-1}]],
      -CoulombGOpt[Take[MatmuOpt[Mat,0],{1,m-1},{1,m-1}]]],   
   If[Mat[[m-1,m]]Sum[Mat[[i,m]],{i,m-1}]<0,
     If[$QuiverVerbose, Message[UnitStepWarn::zero]]
     If[Mat[[m-1,m]]==0,
       1/2 CoulombGOpt[Take[MatmuOpt[Mat,0],{1,m-1},{1,m-1}]],
      -1/2 CoulombGOpt[Take[MatmuOpt[Mat,0],{1,m-1},{1,m-1}]]],
   0]]
,(* type 1 contribution: (m-2,m-1,m) form scaling subset *)
 If[(Mat[[m-2,m-1]]+Mat[[m-1,m]]+Mat[[m-2,m]])Mat[[m-2,m-1]]<0,
   If[Mat[[m-2,m]]+Mat[[m-1,m]]>0,
    CoulombGOpt[MatRedOpt[MatmuOpt[Mat,mu1],m-2]] CoulombGOpt[Take[MatmuOpt[Mat,mu1],{m-2,m},{m-2,m}]],
   -CoulombGOpt[MatRedOpt[MatmuOpt[Mat,mu1],m-2]] CoulombGOpt[Take[MatmuOpt[Mat,mu1],{m-2,m},{m-2,m}]]]
   ,
  If[(Mat[[m-2,m-1]]+Mat[[m-1,m]]+Mat[[m-2,m]])Mat[[m-2,m-1]]==0,
   If[$QuiverVerbose, Message[UnitStepWarn::zero]]
   If[Mat[[m-2,m]]+Mat[[m-1,m]]>0,
    1/2 CoulombGOpt[MatRedOpt[MatmuOpt[Mat,mu1],m-2]] CoulombGOpt[Take[MatmuOpt[Mat,mu1],{m-2,m},{m-2,m}]],
   -1/2 CoulombGOpt[MatRedOpt[MatmuOpt[Mat,mu1],m-2]] CoulombGOpt[Take[MatmuOpt[Mat,mu1],{m-2,m},{m-2,m}]]]
   ,
  0]],
(* type 2 contribution, k=2: (2,...m-3) form scaling subset *)
If[m>4, 
     If[Sum[Mat[[i,j]],{i,2,m-1},{j,i+1,m}]
        (Sum[Mat[[i,j]],{i,2,m-2},{j,i+1,m-1}]+Sum[Mat[[i,m]],{i,m-1}])<0,If[Mat[[1,m]]>0,-CoulombGOpt[Take[MatmuOpt[Mat,mu2],{2,m},{2,m}]],CoulombGOpt[Take[MatmuOpt[Mat,mu2],{2,m},{2,m}]]],0] 
    ,0],(* type 2 contributions, k>2 *)	Sum[Module[{mu3=(Sum[Mat[[i,j]],{i,k,m-1},{j,i+1,m-1}]+Sum[Mat[[i,m]],{i,m-1}])/Sum[Mat[[i,m]],{i,k-1}]},
	If[(Sum[Mat[[i,j]],{i,k,m-1},{j,i+1,m}])
		(Sum[Mat[[i,j]],{i,k,m-2},{j,i+1,m-1}]+Sum[Mat[[i,m]],{i,m-1}])<0,
     If[Sum[Mat[[i,m]],{i,k-1}]>0,
      -CoulombGOpt[MatRedOpt[MatmuOpt[Mat,mu3],k]] CoulombGOpt[Take[MatmuOpt[Mat,mu3],{k,m},{k,m}]] , 
      CoulombGOpt[MatRedOpt[MatmuOpt[Mat,mu3],k]] CoulombGOpt[Take[MatmuOpt[Mat,mu3],{k,m},{k,m}]] ]
    ,
	If[(Sum[Mat[[i,j]],{i,k,m-1},{j,i+1,m}])
		(Sum[Mat[[i,j]],{i,k,m-2},{j,i+1,m-1}]+Sum[Mat[[i,m]],{i,m-1}])==0,
     If[$QuiverVerbose, Message[UnitStepWarn::zero]]
     If[Sum[Mat[[i,m]],{i,k-1}]>0,
      -1/2 CoulombGOpt[MatRedOpt[MatmuOpt[Mat,mu3],k]] CoulombGOpt[Take[MatmuOpt[Mat,mu3],{k,m},{k,m}]] , 
      1/2 CoulombGOpt[MatRedOpt[MatmuOpt[Mat,mu3],k]] CoulombGOpt[Take[MatmuOpt[Mat,mu3],{k,m},{k,m}]] ]
    ,0]]],{k,3,m-3}],
(* type 3 contributions *)	
 Sum[Module[{mu4=(Sum[Mat[[i,j]],{i,k,m-1},{j,i+1,m-1}]+Sum[Mat[[i,m]],{i,m-1}])/Sum[Mat[[i,m]],{i,m-1}]},
    If[(Sum[Mat[[i,j]],{i,k,m-2},{j,i+1,m-1}])
     (Sum[Mat[[i,j]],{i,k,m-2},{j,i+1,m-1}]+Sum[Mat[[i,m]],{i,m-1}])<0,
    If[Sum[Mat[[i,m]],{i,m-1}]>0,
      -CoulombGOpt[MatRedOpt2[MatmuOpt[Mat,mu4],k]]CoulombGOpt[Take[MatmuOpt[Mat,mu4],{k,m-1},{k,m-1}]], 
      CoulombGOpt[MatRedOpt2[MatmuOpt[Mat,mu4],k]] CoulombGOpt[Take[MatmuOpt[Mat,mu4],{k,m-1},{k,m-1}]]]
    ,
    If[(Sum[Mat[[i,j]],{i,k,m-2},{j,i+1,m-1}])
     (Sum[Mat[[i,j]],{i,k,m-2},{j,i+1,m-1}]+Sum[Mat[[i,m]],{i,m-1}])==0,
     If[$QuiverVerbose, Message[UnitStepWarn::zero]]
    If[Sum[Mat[[i,m]],{i,m-1}]>0,
      -1/2 CoulombGOpt[MatRedOpt2[MatmuOpt[Mat,mu4],k]]CoulombGOpt[Take[MatmuOpt[Mat,mu4],{k,m-1},{k,m-1}]], 
      1/2 CoulombGOpt[MatRedOpt2[MatmuOpt[Mat,mu4],k]] CoulombGOpt[Take[MatmuOpt[Mat,mu4],{k,m-1},{k,m-1}]]]
    ,0]]],{k,2,m-3}]},g=0;]]];g]];
    
    CoulombTestOrdering[Mat_,Cvec_,Li_]:=Module[{m,CoulombHessian,Eq,soN,
    Listimsol,Listrealsol,Listord,Listcorrectord,z},
	m=Length[Cvec];
    If[$QuiverVerbose,
      If[m>5,Print["CoulombFNum: the number of centers may be too high for NSolve !"]];  
      If[Length[Cvec]!=m,Print["CoulombFNum: Length of DSZ matrix and FI vector do not match !"]];
      If[Max[Abs[Flatten[Mat+Transpose[Mat]]]]>$QuiverPrecision,
		Print["CoulombFNum: DSZ matrix is not antisymmetric !"]];
      If[Abs[Plus@@Cvec]>$QuiverPrecision,
		Print["CoulombFNum: FI terms do not sum up to zero !"]];
      If[Min[Table[If[l-k+1<Length[Cvec],Abs[Sum[Cvec[[i]],{i,k,l}]],1],
			{k,1,m},{l,k,m}]]<=$QuiverPrecision,
		Print["CoulombFNum: FI sit on wall of marginal stability"]];
      If[Min[Table[Abs[Mat[[i,i+1]]],{i,m-1}]]<=$QuiverPrecision,
		Print["CoulombFNum: Some alpha(i,i+1) vanishes !"]];
      If[Min[Table[Min[Abs[Sum[Mat[[i,i+1]],{i,k,l-1}]],Abs[Sum[Mat[[i,j]],{i,k,l-1},{j,i+1,l}]]],
			{k,1,m},{l,k+1,m}]]<=$QuiverPrecision,
		Print["CoulombFNum: Unstable starting point, try another perturbation"]];
    ];
	CoulombHessian=Table[If[i==j,Mat[[1,i]] z[i]/Abs[z[i]]^3
     +Sum[If[i==k,0,Mat[[i,k]](z[k]-z[i])/Abs[z[k]-z[i]]^3],{k,2,m}],
     -Mat[[i,j]](z[j]-z[i])/Abs[z[j]-z[i]]^3],{i,2,m},{j,2,m}];
	Eq=Flatten[{Table[Sum[If[i==j,0,Mat[[Li[[i]],Li[[j]]]]/(z[Li[[j]]]-z[Li[[i]]])
		Sign[j-i]],{j,m}]-Cvec[[Li[[i]]]],{i,m-1}],{z[1]}}];
	soN=NSolve[Eq==0];
	Listimsol=Table[Chop[Im[Table[z[i],{i,m}]/.soN[[j]]]],{j,Length[soN]}];
	Listrealsol=Flatten[Position[Listimsol,Table[0,{i,m}]]];
	Listord=Table[Table[z[Li[[i]]]<=z[Li[[i+1]]],{i,m-1}]/.{z[i_]->Re[z[i]]}/.soN[[Listrealsol[[j]]]],{j,Length[Listrealsol]}];
	Listcorrectord=Flatten[Position[Listord,Table[True,{i,m-1}]]];
	If[Length[Listcorrectord]>0,
	  Table[ Sign[Det[(CoulombHessian/.{z[i_]->Re[z[i]]
       } /.soN[[Listrealsol[[Listcorrectord[[j]]]]]])]],{j,Length[Listcorrectord]}],
      {}]
    ];

CoulombFNum[Mat_,Cvec_]:=CoulombTestOrdering[Mat,Cvec,Range[Length[Mat]]];

CoulombGNum[Mat_]:=Module[{m,W,vars,Eq,d2W,soN,Listimsol,Listrealsol,Listord,
                           Listcorrectord,z},
    m=Length[Mat];
    If[$QuiverVerbose,
      If[$QuiverNoLoop,Print["CoulombGNum: should not be called since no loop assumed !"]];
      If[m<2, Print["CoulombGNum: requires at least 2 centers !"]];
      If[m>6,Print["CoulombGNum: the number of centers may be too high for NSolve !"]]; 
      If[Max[Abs[Flatten[Mat+Transpose[Mat]]]]>$QuiverPrecision,
		Print["CoulombGNum: DSZ matrix is not antisymmetric !"]];
      If[(m>2) && (Min[Table[Abs[Mat[[i,j]]],{i,m},{j,i+1,m}]]<=$QuiverPrecision),
		Print["CoulombGNum: Beware, some alpha(i,j) vanishes !"]];
      If[Abs[Sum[Mat[[i,j]],{i,m},{j,i+1,m}]]>$QuiverPrecision,
		Print["CoulombGNum: Total angular momentum does not vanish !"]];
    ];
	W=-Sum[Mat[[i,j]]Log[z[j]-z[i]],{i,m-1},{j,i+1,m}]/.{z[1]->0,z[m]->1};
	vars=Table[z[i],{i,2,m-1}];
	Eq=Table[D[W,vars[[i]]],{i,m-2}];
	d2W=Det[Table[D[D[W,vars[[i]]],vars[[j]]],{i,Length[vars]},{j,Length[vars]}]];
	soN=NSolve[Eq==0,vars];
	Listimsol=Table[Chop[Im[Table[z[i],{i,2,m-1}]/.soN[[j]]]],{j,Length[soN]}];
	Listrealsol=Flatten[Position[Listimsol,Table[0,{i,m-2}]]];
	Listord=Table[Table[z[i+1]>z[i],{i,m-1}]/.{z[1]->0,z[m]->1}/.{z[i_]->Re[z[i]]}/.soN[[Listrealsol[[j]]]],{j,Length[Listrealsol]}];
	Listcorrectord=Flatten[Position[Listord,Table[True,{i,m-1}]]];
	If[Length[Listcorrectord]>0,
	Sign[d2W/.{z[i_]->Re[z[i]]}/.soN[[Listrealsol[[Listcorrectord[[1]]]]]]],0]
];

CoulombIndexNum[Mat_,PMat_,Cvec_,y_]:=Module[{m,ListPerm,CoulombHessian,
	  CoulombOrderings,Eq,soN,RMat,RCvec,Listimsol,Listrealsol,Listord,Listcorrectord,z},
	m=Length[Cvec];
	If[Abs[Plus@@Cvec]>$QuiverPrecision,
		Print["CoulombIndexNum: c_i do not sum up to zero"]];
    If[Max[Flatten[PMat-Mat]]>1/2,Print["CoulombIndexNum: PMat is not close to Mat !"]];
	RMat=Table[Random[Integer,{1,1000}],{i,m},{j,m}];
	RMat=1/1000/$QuiverPerturb2 Table[Which[
		i<j,RMat[[i,j]],
		i>j,-RMat[[j,i]],
		i==j,0],{i,m},{j,m}];
	RCvec=1/1000/$QuiverPerturb2 Table[Random[Integer,{1,1000}],{i,m}];
	RCvec[[m]]=-Sum[RCvec[[i]],{i,m-1}];
	ListPerm=DeleteDuplicates[Permutations[Range[m]],#1==Reverse[#2]&];
    Do[ If[Abs[Sum[Cvec[[ListPerm[[j,i]]]],{i,k}]]<=$QuiverPrecision, 
           If[Abs[Sum[Mat[[ListPerm[[j,i1]],ListPerm[[j,i2]]]],
                {i1,k},{i2,k+1,m}]]>$QuiverPrecision,
               Print["CoulombIndexNum: FI sit on wall of marginal stability"];Break[]];
          ],{k,1,IntegerPart[m/2]},{j,Length[ListPerm]}
    ];	
CoulombOrderings=Select[Table[
	  CoulombHessian=Table[If[i==j,(PMat[[1,i]]+RMat[[1,i]]) z[i]/Abs[z[i]]^3+Sum[If[i==k,0,(PMat[[i,k]]+RMat[[i,k]])(z[k]-z[i])/Abs[z[k]-z[i]]^3],{k,2,Length[Cvec]}],-(PMat[[i,j]]+RMat[[i,j]])(z[j]-z[i])/Abs[z[j]-z[i]]^3],{i,2,m},{j,2,m}];
	  Eq=Flatten[{Table[Sum[If[i==j,0,
        (PMat[[ListPerm[[pa,i]],ListPerm[[pa,j]]]]+RMat[[ListPerm[[pa,i]],ListPerm[[pa,j]]]])
        /(z[ListPerm[[pa,j]]]-z[ListPerm[[pa,i]]])Sign[j-i]],{j,Length[Cvec]}]
        -Cvec[[ListPerm[[pa,i]]]]-RCvec[[ListPerm[[pa,i]]]],{i,m}]==0,z[1]==0}];
PrintTemporary["Solving with ordering ",pa];
	  soN=NSolve[Eq,Table[z[i],{i,m}]];
	  Listimsol=Table[Chop[Im[Table[z[i],{i,m}]/.soN[[j]]]],{j,Length[soN]}];
	  Listrealsol=Flatten[Position[Listimsol,Table[0,{i,m}]]];
Listord=Table[Table[z[ListPerm[[pa,i]]]<=z[ListPerm[[pa,i+1]]],{i,m-1}]/.{z[i_]->Re[z[i]]}/.soN[[Listrealsol[[j]]]],{j,Length[Listrealsol]}];
	  Listcorrectord=Flatten[Position[Listord,Table[True,{i,m-1}]]];
	  If[Length[Listcorrectord]>1,Print["CoulombIndexNum: ",ListPerm[[pa]]," gives ",Length[Listcorrectord]," solutions"]];
	  If[Length[Listcorrectord]>0,
Print[ {ListPerm[[pa]],
		Sum[Mat[[ListPerm[[pa,i]],ListPerm[[pa,j]]]],{i,m},{j,i+1,m}],
		Sum[Sign[Det[(CoulombHessian/.{z[i_]->Re[z[i]]}/.
			soN[[Listrealsol[[Listcorrectord[[j]]]]]])]],{j,Length[Listcorrectord]}]}];
	   {ListPerm[[pa]],
		Sum[Mat[[ListPerm[[pa,i]],ListPerm[[pa,j]]]],{i,m},{j,i+1,m}],
		Sum[Sign[Det[(CoulombHessian/.{z[i_]->Re[z[i]]}/.
			soN[[Listrealsol[[Listcorrectord[[j]]]]]])]],{j,Length[Listcorrectord]}]}]
		,{pa,1,Length[ListPerm]}]
,Length[#]>0&
    ];
    Print["CoulombIndexNum:",Table[CoulombOrderings[[i,1]],{i,Length[CoulombOrderings]}]];
	Simplify[(-1)^(Sum[$QuiverMultiplier Mat[[i,j]],{i,m},{j,i+1,m}]+m-1)
Table[CoulombOrderings[[i,3]](y^($QuiverMultiplier CoulombOrderings[[i,2]])+(-1)^(m+1)
y^(-$QuiverMultiplier CoulombOrderings[[i,2]])),{
	i,Length[CoulombOrderings]}]/(y-1/y)^(m-1)]];

(* evaluate Coulombg numerically *)
EvalCoulombIndexNum[Mat_,PMat_,Cvec_,f_]:=f/.{Coulombg[Li_,y_]:>CoulombIndexNum[
	Table[Sum[Li[[i,k]]Li[[j,l]]Mat[[k,l]],{k,Length[Mat]},{l,Length[Mat]}],
      {i,Length[Li]},{j,Length[Li]}],
	Table[Sum[Li[[i,k]]Li[[j,l]]PMat[[k,l]],{k,Length[Mat]},{l,Length[Mat]}],
      {i,Length[Li]},{j,Length[Li]}],
	Table[Sum[Li[[i,k]] Cvec[[k]],{k,Length[Mat]}],{i,Length[Li]}],y]};



(* ::Section:: *)
(*Coulomb branch formula *)


CoulombBranchFormula[Mat_,Cvec_,Nvec_]:=Module[{RMat,QPoinca,ListH,ListCoef,soMinimalModif,soH,Cvec0},
  If[Length[Union[{Length[Cvec],Length[Mat],Length[Nvec]}]]>1, 
      Print["CoulombBranchFormula: Length of DSZ matrices, FI and dimension vectors do not match !"]];
  If[Max[Abs[Flatten[Mat+Transpose[Mat]]]]>$QuiverPrecision,
		Print["CoulombBranchFormula: DSZ matrix is not antisymmetric !"]];
  If[Max[Nvec]<0,Print["CoulombBranchFormula: The dimension vector must be positive !"]];
  If[Plus@@Nvec==0,Return[0]];
  If[Plus@@Nvec==1,Return[1]];
  Cvec0=Cvec-(Plus@@(Nvec Cvec))/(Plus@@Nvec);
  If[(Abs[Plus@@(Nvec Cvec)]>$QuiverPrecision)&&$QuiverVerbose,       
		Print["CoulombBranchFormula: FI terms do not sum up to zero, shifting",Cvec," to ",Cvec0];
  ];  
  RMat=Table[Random[Integer,{1,1000}],{i,Length[Mat]},{j,Length[Mat]}];
  RMat=1/1000/$QuiverPerturb1 Table[Which[i<j,RMat[[i,j]],i>j,-RMat[[j,i]],i==j,0],{i,Length[Mat]},{j,Length[Mat]}];
  If[$QuiverVerbose,PrintTemporary["CoulombBranchFormula: Constructing Poincar\[EAcute] polynomial..."]]; 
  QPoinca=SimplifyOmSmultbasis[
	QuiverPoincarePolynomialExpand[Mat,Mat+RMat,Cvec0,Nvec,QuiverPoincarePolynomial[Nvec,y]]];
  If[$QuiverNoLoop,
    If[$QuiverDisplayCoulombH,
       {SwapFugacity[SimplifyOmSbasis[QPoinca/.{CoulombH[x__]:>0}]],{}},
       SwapFugacity[SimplifyOmSbasis[QPoinca/.{CoulombH[x__]:>0}]]
    ]   
  ,
  (*else *)  
     Module[{},
       soH=CoulombHSubQuivers[Mat,Mat+RMat,Nvec,y];
       {ListH,ListCoef}=ListCoulombH[Nvec,QPoinca];       
       If[Length[ListH]==0,
		soMinimalModif={},
        soMinimalModif=Simplify[SolveCoulombH[ListH,ListCoef,soH],
             $QuiverMultiplierAssumption]]
     ];
     If[$QuiverVerbose,PrintTemporary["CoulombBranchFormula: Substituting CoulombH factors..."]]; 
     If[$QuiverDisplayCoulombH,
       {SwapFugacity[SimplifyOmSbasis[QPoinca/.soMinimalModif/.soH]],
Union[Flatten[{soH,soMinimalModif}]]/.y$->y},
        SwapFugacity[SimplifyOmSbasis[QPoinca/.soMinimalModif/.soH]]
     ]
  ]
];

CoulombBranchFormula[Mat_,Cvec_,Nvec_,y_]:=Module[{},
  Print["CoulombBranchFormula: Obsolete syntax, argument y should be dropped"];
  CoulombBranchFormula[Mat,Cvec,Nvec]
];

CoulombBranchFormulaFromH[Mat_,Cvec_,Nvec_,soH_]:=Module[{RMat,QPoinca,Cvec0=Cvec},
  If[Length[Union[{Length[Cvec],Length[Mat],Length[Nvec]}]]>1, 
      Print["CoulombBranchFormulaFromH: Length of DSZ matrices, FI and dimension vectors do not match !"]];
  If[Max[Abs[Flatten[Mat+Transpose[Mat]]]]>$QuiverPrecision,
		Print["CoulombBranchFormulaFromH: DSZ matrix is not antisymmetric !"]];
  If[Max[Nvec]<0,Print["CoulombBranchFormulaFromH: The dimension vector must be positive !"]];
  If[Plus@@Nvec==0,Return[0]];
  If[Plus@@Nvec==1,Return[1]];
  Cvec0=Cvec-(Plus@@(Nvec Cvec))/(Plus@@Nvec);
  If[(Abs[Plus@@(Nvec Cvec)]>$QuiverPrecision)&&$QuiverVerbose,      
		Print["CoulombBranchFormulaFromH: FI terms do not sum up to zero, shifting",Cvec," to ",Cvec0];
  ];
  RMat=Table[Random[Integer,{1,1000}],{i,Length[Mat]},{j,Length[Mat]}];
  RMat=1/1000/$QuiverPerturb1 Table[Which[i<j,RMat[[i,j]],i>j,-RMat[[j,i]],i==j,0],{i,Length[Mat]},{j,Length[Mat]}];
  PrintTemporary["CoulombBranchFormulaFromH: Constructing Poincar\[EAcute] polynomial..."]; 
  QPoinca=SimplifyOmSmultbasis[
	QuiverPoincarePolynomialExpand[Mat,Mat+RMat,Cvec0,Nvec,QuiverPoincarePolynomial[Nvec,y]]];
  If[$QuiverNoLoop,
       SwapFugacity[SimplifyOmSbasis[QPoinca/.{CoulombH[x__]:>0}]]       
  , (*else *)  
     Module[{},
       If[$QuiverVerbose,PrintTemporary["CoulombBranchFormulaFromH: Substituting your CoulombH factors..."]]; 
       SwapFugacity[SimplifyOmSbasis[QPoinca/.soH]]
     ]
  ]
];

CoulombBranchFormulaFromH[Mat_,Cvec_,Nvec_,soH_,y_]:=Module[{},
  Print["CoulombBranchFormulaFromH: Obsolete syntax, argument y should be dropped"];
  CoulombBranchFormulaFromH[Mat,Cvec,Nvec,soH]
];





(* step by step *)

QuiverPoincarePolynomialRat[gam_,y_]:=Module[{ListAllPart},
	ListAllPart=ListAllPartitions[gam];
    Sum[Coulombg[ListAllPart[[i]],y]SymmetryFactor[ListAllPart[[i]]]
		Product[OmTRat[ListAllPart[[i,j]],y],{j,Length[ListAllPart[[i]]]}],
		{i,Length[ListAllPart]}]];

QuiverPoincarePolynomial[gam_,y_]:=DivisorSum[GCD@@gam,
	MoebiusMu[#]/# (y-1/y)/(y^#-y^(-#)) QuiverPoincarePolynomialRat[gam/#,y^#]&];

(* evaluate Coulombg using induction rule *)
EvalCoulombIndex[Mat_,PMat_,Cvec_,f_]:=f/.{Coulombg[Li_,y_]:>
  If[$QuiverCoulombOpt==1,CoulombIndexOpt[
	Table[Sum[Li[[i,k]]Li[[j,l]]Mat[[k,l]],{k,Length[Mat]},{l,Length[Mat]}],
      {i,Length[Li]},{j,Length[Li]}],
	Table[Sum[Li[[i,k]]Li[[j,l]]PMat[[k,l]],{k,Length[Mat]},{l,Length[Mat]}],
      {i,Length[Li]},{j,Length[Li]}],
	Table[Sum[Li[[i,k]] Cvec[[k]],{k,Length[Mat]}],{i,Length[Li]}],y],
CoulombIndex[
	Table[Sum[Li[[i,k]]Li[[j,l]]Mat[[k,l]],{k,Length[Mat]},{l,Length[Mat]}],
      {i,Length[Li]},{j,Length[Li]}],
	Table[Sum[Li[[i,k]]Li[[j,l]]PMat[[k,l]],{k,Length[Mat]},{l,Length[Mat]}],
      {i,Length[Li]},{j,Length[Li]}],
	Table[Sum[Li[[i,k]] Cvec[[k]],{k,Length[Mat]}],{i,Length[Li]}],y]]};

(* evaluate Coulombg using induction rule in attractor chamber *)
EvalCoulombIndexAtt[Mat_,PMat_,f_]:=f/.{Coulombg[Li_,y_]:>
  If[$QuiverCoulombOpt==1,CoulombIndexOpt[
	Table[Sum[Li[[i,k]]Li[[j,l]]Mat[[k,l]],{k,Length[Mat]},{l,Length[Mat]}],
      {i,Length[Li]},{j,Length[Li]}],
	Table[Sum[Li[[i,k]]Li[[j,l]]PMat[[k,l]],{k,Length[Mat]},{l,Length[Mat]}],
      {i,Length[Li]},{j,Length[Li]}],-Table[Sum[Li[[i,k]]Li[[j,l]]PMat[[k,l]],{k,Length[Mat]},{l,Length[Mat]},{j,Length[Li]}],
      {i,Length[Li]}],y],
CoulombIndex[
	Table[Sum[Li[[i,k]]Li[[j,l]]Mat[[k,l]],{k,Length[Mat]},{l,Length[Mat]}],
      {i,Length[Li]},{j,Length[Li]}],
	Table[Sum[Li[[i,k]]Li[[j,l]]PMat[[k,l]],{k,Length[Mat]},{l,Length[Mat]}],
      {i,Length[Li]},{j,Length[Li]}],-Table[Sum[Li[[i,k]]Li[[j,l]]PMat[[k,l]],{k,Length[Mat]},{l,Length[Mat]},{j,Length[Li]}],
      {i,Length[Li]}],y]]};
      
QuiverPoincarePolynomialExpand[Mat_,PMat_,Cvec_,Nvec_,QPoinca_]:=OmSNoLoopToZero[Mat,
    CoulombHNoLoopToZero[PMat,
	OmTToOmS[EvalCoulombIndex[Mat,PMat,Cvec,OmTNoLoopToZero[PMat,QPoinca]]]]];

ListCoulombH[Nvec_,QPoinca_]:=Module[{Li,ListMonomials,ListCoulombHFac,ListCoeffMonomials,ListPick,
	ListCoeffMonomialsReduced,ListCoulombHReduced},
  Li=ListAllPartitionsMult[Nvec];
  ListMonomials=Table[Product[OmS[Li[[j,i,1]],y^Li[[j,i,2]]],{i,Length[Li[[j]]]}],{j,Length[Li]}];
  ListCoulombHFac=Table[
           CoulombH[Table[Li[[j,i,1]],{i,Length[Li[[j]]]}],
                    Table[Li[[j,i,2]],{i,Length[Li[[j]]]}],y],{j,Length[Li]}]; 
  ListCoeffMonomials=Table[Coefficient[QPoinca,ListMonomials[[i]]],{i,Length[ListMonomials]}];
  ListPick=Table[!(D[ListCoeffMonomials[[i]],ListCoulombHFac[[i]]]===0),{i,Length[ListMonomials]}];  
  ListCoeffMonomialsReduced=Pick[ListCoeffMonomials,ListPick];
  ListCoulombHReduced=Pick[ListCoulombHFac,ListPick];
  {ListCoulombHReduced,ListCoeffMonomialsReduced}
];

SolveCoulombH[ListCoulombHReduced_,ListCoeffMonomialsReduced_,soH_]:=Module[{soCoulombH},
	soCoulombH=Simplify[Solve[
       (ListCoeffMonomialsReduced/.soH)==0,ListCoulombHReduced][[1]]];
	Table[(ListCoulombHReduced[[i]]/.y->y_)->
      Simplify[-MinimalModif[ListCoulombHReduced[[i]]/.soCoulombH]
       +(ListCoulombHReduced[[i]]/.soCoulombH)]/.y->y$,{i,Length[ListCoulombHReduced]}]
];

CoulombHSubQuivers[Mat_,PMat_,Nvec_,y_]:=Module[{Li},
	Li=ListSubQuivers[Nvec];
	CoulombHSubQuiversFixedLevel[Mat,PMat,Li,(Plus@@Nvec)-1,y]
];

CoulombHSubQuiversFixedLevel[Mat_,PMat_,Li_,m_,y_]:=Module[{LiLevel,ListCoulombHLevel,QPoinca,ListH,ListCoef,
	soH,soMinimalModif},
	If[m<3,{},
	  LiLevel=Select[Li,Plus@@#==m&];	
		ListCoulombHLevel=CoulombHSubQuiversFixedLevel[Mat,PMat,Li,m-1,y];
		soH=ListCoulombHLevel;
		Do[
         If[$QuiverVerbose,PrintTemporary["Evaluating CoulombH factors for dimension vector ",LiLevel[[i]]]];
        QPoinca=SimplifyOmSmultbasis[QuiverPoincarePolynomialExpand[Mat,PMat,
                AttractorFI[Mat,LiLevel[[i]]]+
                RandomFI[LiLevel[[i]]]/$QuiverPerturb1,LiLevel[[i]],QuiverPoincarePolynomial[LiLevel[[i]],y]]];
	     {ListH,ListCoef}=ListCoulombH[LiLevel[[i]],QPoinca];
         If[Length[ListH]==0,
	      soMinimalModif={},    
          soMinimalModif=Simplify[SolveCoulombH[ListH,ListCoef,ListCoulombHLevel],
          $QuiverMultiplierAssumption\[Element]Integers];
		 soH=Append[soH,(soMinimalModif)];
		 ];
        ,{i,Length[LiLevel]}];	   
	Union[Flatten[soH]]
	]
];

(* minimal modif hypothesis , assuming that argument is invariant under y->1/y *)
MinimalModif[f_]:=Module[{A,ListZeros,u,so},
  If[IntegerQ[$QuiverMultiplier],
	A=(1/u-u)(f/.{y->u})/(1-u y)/(1-u/y);
	Residue[A,{u,0}],
 (* else *)
    so=Solve[Denominator[Factor[f]]==0,y,Complexes];
    If[Length[so]==0,ListZeros={},
	      ListZeros=Union[y/.Solve[Denominator[Factor[f]]==0,y,Complexes]]
    ];
	A=(1/u-u)(f/.{y->u})/(1-u y)/(1-u/y);
	(*-1/2Simplify[Residue[A,{u,y}]+Residue[A,{u,1/y}]*) 
	f-1/2Simplify[Sum[If[ListZeros[[i]]==0,0,Residue[A,{u,ListZeros[[i]]}]],{i,Length[ListZeros]}]]
 ]
];

MinimalModifFast[f_]:=Module[{u},Residue[(1/u-u)(f/.{y->u})/(1-u y)/(1-u/y),{u,0}]];




(* ::Section:: *)
(*Higgs branch formula *)


HiggsBranchFormula[Mat_,Cvec_,Nvec_]:=Module[{Cvec0},
  If[Length[Union[{Length[Cvec],Length[Mat],Length[Nvec]}]]>1, 
      Print["HiggsBranchFormula: Length of DSZ matrices, FI and dimension vectors do not match !"]];
  If[Max[Abs[Flatten[Mat+Transpose[Mat]]]]>$QuiverPrecision,
		Print["HiggsBranchFormula: DSZ matrix is not antisymmetric !"]];
  If[Max[Nvec]<0,Print["HiggsBranchFormula: The dimension vector must be positive !"]];
  If[Plus@@Nvec==0,Return[0]];
  If[Plus@@Nvec==1,Return[1]];
  Cvec0=Cvec-(Plus@@(Nvec Cvec))/(Plus@@Nvec);
  If[(Abs[Plus@@(Nvec Cvec)]>$QuiverPrecision)&&$QuiverVerbose,
		Print["HiggsBranchFormula: FI terms do not sum up to zero, shifting",Cvec," to ",Cvec0];
  ];   
 EvalQFact[EvalHiggsG[Mat,Cvec0,OmbToHiggsG[OmToOmb[Om[Nvec,y]]]]]
];

HiggsBranchFormula[Mat_,Cvec_,Nvec_,y_]:=Module[{},
  Print["HiggsBranchFormula: Obsolete syntax, argument y should be dropped"];
  HiggsBranchFormula[Mat,Cvec,Nvec]
];

StackInvariant[Mat_,Cvec_,Nvec_,y_]:=Module[{m,JKListAllPermutations,pa,Cvec0},
  m=Length[Nvec];
  If[Max[Nvec]<0,Print["StackInvariant: The dimension vector must be positive !"]];
  If[Plus@@Nvec==0,Return[0]];
  If[Plus@@Nvec==1,Return[1]];
  Cvec0=Cvec-(Plus@@(Nvec Cvec))/(Plus@@Nvec);
  pa=Flatten[Map[Permutations,ListAllPartitions[Nvec]],1];
  If[$QuiverVerbose,
    If[Length[Union[{Length[Cvec],Length[Mat],Length[Nvec]}]]>1, 
        Print["StackInvariant: Length of DSZ matrix, FI and dimension vectors do not match !"]];
    If[Max[Abs[Flatten[Mat+Transpose[Mat]]]]>$QuiverPrecision,
		Print["StackInvariant: DSZ matrix is not antisymmetric !"]];
  If[(Abs[Plus@@(Nvec Cvec)]>$QuiverPrecision)&&$QuiverVerbose,
		Print["StackInvariant: FI terms do not sum up to zero, shifting",Cvec," to ",Cvec0];
    ];   
  PrintTemporary["StackInvariant: summing ", Length[pa]," ordered partitions"];
  ];
  (-y)^( Sum[-QuiverMultiplierMat[k,l] Max[Mat[[k,l]],0]Nvec[[k]]Nvec[[l]],{k,m},{l,m}]-1+Plus@@ Nvec)
	   (y^2-1)^(1-Plus@@Nvec)
	Sum[If[(Length[pa[[i]]]==1) ||And@@Table[Sum[Cvec0[[k]] pa[[i,a,k]],{a,b},{k,m}]>0,{b,Length[pa[[i]]]-1}],
      (-1)^(Length[pa[[i]]]-1)
       y^(2 Sum[Max[QuiverMultiplierMat[l,k] Mat[[l,k]],0] pa[[i,a,k]]pa[[i,b,l]],
    {a,1,Length[pa[[i]]]},{b,a,Length[pa[[i]]]},{k,m},{l,m}])/
    Product[QFact[pa[[i,j,k]],y] ,{j,1,Length[pa[[i]]]},{k,m}],0],{i,Length[pa]}]
];



AbelianStackInvariant[Mat_,Cvec_,y_]:=StackInvariant[Mat,Cvec,ConstantArray[1,Length[Cvec]],y];

(* AbelianStackInvariant[Mat_,Cvec_,y_]:=Module[{m,JKListAllPermutations,pa,ListPerm,Cvec0},
  m=Length[Cvec];
  If[Max[Nvec]<0,Print["AbelianStackInvariant: The dimension vector must be positive !"]];
  If[Plus@@Nvec==0,Return[0]];
  If[Plus@@Nvec==1,Return[1]];
  If[$QuiverVerbose,
    If[Length[Union[{Length[Cvec],Length[Mat]}]]>1, 
        Print["AbelianStackInvariant: Length of DSZ matrix and FI  vectors do not match !"]];
    If[Max[Abs[Flatten[Mat+Transpose[Mat]]]]>$QuiverPrecision,
		Print["AbelianStackInvariant: DSZ matrix is not antisymmetric !"]];
  Cvec0=Cvec-(Plus@@(Nvec Cvec))/(Plus@@Nvec);
  pa=Flatten[Map[Permutations,ListAllPartitions[ConstantArray[1,m]]],1];
  If[(Abs[Plus@@(Nvec Cvec)]>$QuiverPrecision)&&$QuiverVerbose,
 		Print["AbelianStackInvariant: FI terms do not sum up to zero, shifting",Cvec," to ",Cvec0];
   ];   
   ListPerm=Permutations[Range[m]];
    Do[ If[Abs[Sum[Cvec0[[ListPerm[[j,i]]]],{i,k}]]<=$QuiverPrecision, 
           If[Abs[Sum[Mat[[ListPerm[[j,i1]],ListPerm[[j,i2]]]],
                {i1,k},{i2,k+1,m}]]>$QuiverPrecision,
               Print["AbelianStackInvariant: FI sit on wall of marginal stability"];
               Break[],
			   Print["AbelianStackInvariant: FI sit on wall of threshold stability"];
               Break[]
             ];
          ],{k,1,IntegerPart[m/2]},{j,Length[ListPerm]}
    ];
    PrintTemporary["AbelianStackInvariant: summing ", Length[pa]," ordered partitions"];
  ];	
  (-y)^($QuiverMultiplier Sum[-Max[Mat[[k,l]],0],{k,m},{l,m}]-1+m)
	   (y^2-1)^(1-m)
	Sum[If[(Length[pa[[i]]]==1) ||And@@Table[Sum[Cvec0[[k]] pa[[i,a,k]],{a,b},{k,m}]>0,
          {b,Length[pa[[i]]]-1}],
      (-1)^(Length[pa[[i]]]-1)
       y^(2$QuiverMultiplier  Sum[Max[Mat[[l,k]],0] pa[[i,a,k]]pa[[i,b,l]],
    {a,1,Length[pa[[i]]]},{b,a,Length[pa[[i]]]},{k,m},{l,m}])/
    Product[QFact[pa[[i,j,k]],y] ,{j,1,Length[pa[[i]]]},{k,m}],0],{i,Length[pa]}]
];
*)

QDeformedFactorial[n_,y_]:=If[n<0,Print["QDeformedFactorial[n,y] is defined only for n>=0"],
		If[n==0,1,(y^(2n)-1)/(y^2-1)QDeformedFactorial[n-1,y]]];

EvalQFact[f_]:=f/.{QFact[n_,y_]:>QDeformedFactorial[n,y]};

StackInvariantToOmb[gam_,y_]:=Module[{Li,gcd},
	gcd=GCD@@gam;
	Li=Flatten[Map[Permutations,ListAllPartitions[{gcd}]],1];
	-(y-1/y)Sum[Product[-Omb[gam Li[[i,j,1]]/gcd,y]/(y-1/y),{j,Length[Li[[i]]]}]/Length[Li[[i]]]!,{i,Length[Li]}]
];

HiggsGToOmb[f_]:=f/.{HiggsG[gam_,y_]:>Module[{Li,gcd},
	gcd=GCD@@gam;
	Li=Flatten[Map[Permutations,ListAllPartitions[{gcd}]],1];
	Sum[(-1)^(Length[Li[[i]]]-1)Product[Omb[gam Li[[i,j,1]]/gcd,y],{j,Length[Li[[i]]]}]/Length[Li[[i]]]!/(y-1/y)^(Length[Li[[i]]]-1),
	{i,Length[Li]}]]};

OmbToHiggsG[f_]:=f/.{Omb[gam_,y_]:>Module[{Li,gcd},
	gcd=GCD@@gam;
	Li=Flatten[Map[Permutations,ListAllPartitions[{gcd}]],1];
	Sum[
	   Product[HiggsG[gam Li[[i,j,1]]/gcd,y],{j,Length[Li[[i]]]}]/Length[Li[[i]]]/(y-1/y)^(Length[Li[[i]]]-1),
	{i,Length[Li]}]]};

HiggsGToOmb[Cvec_,f_]:=f/.{HiggsG[gam_,y_]:>Module[{Li,ListAllPart,ListAllSamePhase},
	ListAllPart=ListAllPartitions[gam];
ListAllSamePhase=Table[Length[Union[Map[Cvec #&,ListAllPart[[i]]]]]==1,{i,Length[ListAllPart]}];
	Li=Flatten[Map[Permutations,Pick[ListAllPart,ListAllSamePhase]],1];
Sum[(-1)^(Length[Li[[i]]]-1)Product[Omb[Li[[i,j]],y],{j,Length[Li[[i]]]}]/Length[Li[[i]]]!/(y-1/y)^(Length[Li[[i]]]-1),
	{i,Length[Li]}]]};

OmbToHiggsG[Cvec_,f_]:=f/.{Omb[gam_,y_]:>Module[{Li,ListAllPart,ListAllSamePhase},
		ListAllPart=ListAllPartitions[gam];
ListAllSamePhase=Table[Length[Union[Map[Cvec #&,ListAllPart[[i]]]]]==1,{i,Length[ListAllPart]}];
	Li=Flatten[Map[Permutations,Pick[ListAllPart,ListAllSamePhase]],1];
	Sum[
	   Product[HiggsG[Li[[i,j]],y],{j,Length[Li[[i]]]}]/Length[Li[[i]]]/(y-1/y)^(Length[Li[[i]]]-1),
	{i,Length[Li]}]]};

EvalHiggsG[Mat_,Cvec_,f_]:=f/.{HiggsG[gam_,y_]:>StackInvariant[Mat,Cvec,gam,y]};

EvalHiggsGGen[Mat_,Cvec_,f_]:=f/.{HiggsG[gam_,y_]:>StackInvariantGen[Mat,Cvec,gam,y]};

EvalHiggsg[Mat_,Cvec_,f_]:=f/.{Higgsg[Li_,y_]:>AbelianStackInvariant[
	Table[Sum[Li[[i,k]]Li[[j,l]]Mat[[k,l]],{k,Length[Mat]},{l,Length[Mat]}],
      {i,Length[Li]},{j,Length[Li]}],
	Table[Sum[Li[[i,k]] Cvec[[k]],{k,Length[Mat]}],{i,Length[Li]}],y]};

StackInvariantGen[Mat_,Cvec_,Nvec_,y_]:=Module[{m,JKListAllPermutations,pa,Cvec0,Eu},
  (* differs from StackInvariant by y\[Rule]1/y ! *)
  m=Length[Nvec];
  If[Max[Nvec]<0,Print["StackInvariantGen: The dimension vector must be positive !"]];
  If[Plus@@Nvec==0,Return[0]];
  (* If[Plus@@Nvec==1,Return[1]]; *)
  Cvec0=Cvec-(Plus@@(Nvec Cvec))/(Plus@@Nvec);
  pa=Flatten[Map[Permutations,ListAllPartitions[Nvec]],1];
  If[$QuiverVerbose,
    If[Length[Union[{Length[Cvec],Length[Mat],Length[Nvec]}]]>1, 
        Print["StackInvariantGen: Length of DSZ matrix, FI and dimension vectors do not match !"]];
    If[(Abs[Plus@@(Nvec Cvec)]>$QuiverPrecision)&&$QuiverVerbose,
		Print["StackInvariantGen: FI terms do not sum up to zero, shifting",Cvec," to ",Cvec0];
    ];   
  PrintTemporary["StackInvariantGen: summing ", Length[pa]," ordered partitions"];
  ];
    Eu=EulerForm[Mat];
(1/y-y) (-y)^(Sum[Eu[[k,l]] Nvec[[k]] Nvec[[l]],{k,m},{l,m}])
	Sum[If[(Length[pa[[i]]]==1) ||And@@Table[Sum[Cvec0[[k]] pa[[i,a,k]],{a,b},{k,m}]>0,{b,Length[pa[[i]]]-1}],
      (-1)^(Length[pa[[i]]]-1)
       y^(-2  Sum[ Eu[[l,k]] pa[[i,a,k]]pa[[i,b,l]],
    {a,1,Length[pa[[i]]]},{b,a,Length[pa[[i]]]},{k,m},{l,m}])/
    Product[(1-y^(-2 l)),{j,1,Length[pa[[i]]]},{k,m},{l,1,pa[[i,j,k]]}],0],{i,Length[pa]}]
];

EulerForm[Mat_]:=Table[If[k==l,1,0]-QuiverMultiplierMat[k,l] Max[Mat[[k,l]],0],{k,Length[Mat]},{l,Length[Mat]}];

SubVectors[Nvec_]:=Module[{Li},If[Length[Nvec]<=1,Table[{i},{i,0,Nvec[[1]]}],
Li=SubVectors[Drop[Nvec,1]];
Flatten[Table[Flatten[{i,Li[[j]]}],{i,0,Nvec[[1]]},{j,Length[Li]}],1]]];

StackInvariantFast[Mat_,Cvec_,Nvec_,y_]:=Module[{Eu,Li,Cvec0,ReinekeMatrix}, 
  If[Max[Nvec]<0,Print["StackInvariantFast: The dimension vector must be positive !"]];
       If[Plus@@Nvec==0,Return[0]]; If[Length[Union[{Length[Cvec],Length[Mat],Length[Nvec]}]]>1, 
Print["StackInvariantFast: Length of DSZ matrix, FI and dimension vectors do not match !"]];
Cvec0=Cvec-(Plus@@(Nvec Cvec))/(Plus@@Nvec);
Eu=EulerForm[Mat];
If[$QuiverVerbose,
          If[(Abs[Plus@@(Nvec Cvec)]>$QuiverPrecision)&&$QuiverVerbose,
		Print["StackInvariantFast: FI terms do not sum up to zero, shifting",Cvec," to ",Cvec0];
    ]];   
Li=Union[Flatten[{{Nvec},{ConstantArray[0,Length[Nvec]]},Select[SubVectors[Nvec],# . Cvec0>0 &]},1]];
ReinekeMatrix=Table[If[i==j,1,If[Max[Li[[i]]-Li[[j]]]<=0,(-y)^(-Li[[i]] . (Transpose[Eu]-Eu) . Li[[j]]-(Li[[j]]-Li[[i]]) . Eu . (Li[[j]]-Li[[i]]))/
Product[1-y^(-2l),{k,Length[Nvec]},{l,1,Li[[j,k]]-Li[[i,k]]}]
,0]],{i,Length[Li]},{j,Length[Li]}];
If[$QuiverVerbose,PrintTemporary["StackInvariantFast: Inverting matrix of size ",Length[Li]]];
(y-1/y)Inverse[ReinekeMatrix][[1,Length[Li]]]
];

EvalReinekeIndex[Mat_,Cvec_,f_]:=f/.{Coulombg[Li_,y_]:>ReinekeIndex[
	Table[Sum[Li[[i,k]]Li[[j,l]]Mat[[k,l]],{k,Length[Mat]},{l,Length[Mat]}],
      {i,Length[Li]},{j,Length[Li]}],
	Table[Sum[Li[[i,k]] Cvec[[k]],{k,Length[Mat]}],{i,Length[Li]}],y]};

ReinekeIndex[Mat_,Cvec_,y_]:=Module[{m,RCvec},
m=Length[Cvec];
 If[(Abs[Plus@@(Cvec)]>$QuiverPrecision),       
		Print["ReinekeIndex: FI terms do not sum up to zero"]] ;
RCvec=1/1000/$QuiverPerturb2 Table[Random[Integer,{1,1000}]/1000,{i,m}];
	RCvec[[m]]=-Sum[RCvec[[i]],{i,m-1}];
EvalQFact[AbelianStackInvariant[Mat,Cvec+RCvec,y]]
];


(* ::Section:: *)
(*Mutations*)


(* MutateRight[{Mat_,Cvec_,Nvec_},k_]:=Module[{m},
  m=Length[Mat];
{Table[If[(i==k)||(j==k),-Mat[[i,j]],Mat[[i,j]]+$QuiverMutationMult Max[0,Mat[[i,k]] Mat[[k,j]]] Sign[Mat[[k,j]]]],{i,m},{j,m}],
 Table[If[i==k,-Cvec[[i]],Cvec[[i]]+$QuiverMutationMult Max[0,Mat[[i,k]]] Cvec[[k]]],{i,m}],
 Table[If[i==k,-Nvec[[i]]+Sum[Nvec[[j]] $QuiverMutationMult Max[0,Mat[[j,k]]],{j,m}],Nvec[[i]]],{i,m}]}];

MutateLeft[{Mat_,Cvec_,Nvec_},k_]:=Module[{m},
  m=Length[Mat];
{Table[If[(i==k)||(j==k),-Mat[[i,j]],Mat[[i,j]]+$QuiverMutationMult Max[0,Mat[[i,k]] Mat[[k,j]]] Sign[Mat[[k,j]]]],{i,m},{j,m}],
 Table[If[i==k,-Cvec[[i]],Cvec[[i]]+$QuiverMutationMult Max[0,-Mat[[i,k]]] Cvec[[k]]],{i,m}],   
 Table[If[i==k,-Nvec[[i]]+Sum[Nvec[[j]] $QuiverMutationMult Max[0,-Mat[[j,k]]],{j,m}],Nvec[[i]]],{i,m}]}];

MutateRightList[Mat_,Cvec_,Nvec_,klist_]:=Module[{m,Mat2,Cvec2,Nvec2,k},
  If[Length[klist]>1,
    {Mat2,Cvec2,Nvec2}=MutateRightList[Mat,Cvec,Nvec,Drop[klist,-1]]; 
       k=Last[klist];,
    {Mat2,Cvec2,Nvec2}={Mat,Cvec,Nvec};
       k=klist[[1]];
  ];
  m=Length[Mat2];
  {Table[If[(i==k)||(j==k),-Mat2[[i,j]],Mat2[[i,j]]+$QuiverMutationMult Max[0,Mat2[[i,k]] Mat2[[k,j]]] Sign[Mat2[[k,j]]]],{i,m},{j,m}],
   Table[If[i==k,-Cvec2[[i]],Cvec2[[i]]+$QuiverMutationMult Max[0,Mat2[[i,k]]] Cvec2[[k]]],{i,m}],
   Table[If[i==k,-Nvec2[[i]]+Sum[Nvec2[[j]] $QuiverMutationMult Max[0,Mat2[[j,k]]],{j,m}],Nvec2[[i]]],{i,m}]}];
*)

Mutate[Mat_,klist_]:=Module[{m,Mat2,k},
  Which[Length[klist]>1,
    Mat2=Mutate[Mat,Drop[klist,-1]]; k=Last[klist];,
	Length[klist]==1,  Mat2=Mat; k=klist[[1]],
    Length[klist]==0,  Mat2=Mat; k=klist;
 ];
  m=Length[Mat2]; 
Table[If[(i==k)||(j==k),-Mat2[[i,j]],Mat2[[i,j]]+$QuiverMutationMult Max[0,Mat2[[i,k]] Mat2[[k,j]]] Sign[Mat2[[k,j]]]],{i,m},{j,m}]
];

MutateRight[Mat_,Cvec_,Nvec_,klist_]:=Module[{m,Mat2,Cvec2,Nvec2,k},
  Which[Length[klist]>1,
    {Mat2,Cvec2,Nvec2}=MutateRight[Mat,Cvec,Nvec,Drop[klist,-1]]; k=Last[klist];,
	Length[klist]==1,  {Mat2,Cvec2,Nvec2}={Mat,Cvec,Nvec}; k=klist[[1]],
    Length[klist]==0,  {Mat2,Cvec2,Nvec2}={Mat,Cvec,Nvec}; k=klist;
  ];
  m=Length[Mat2]; 
  {Table[If[(i==k)||(j==k),-Mat2[[i,j]],Mat2[[i,j]]+$QuiverMutationMult Max[0,Mat2[[i,k]] Mat2[[k,j]]] Sign[Mat2[[k,j]]]],{i,m},{j,m}],
   Table[If[i==k,-Cvec2[[i]],Cvec2[[i]]+$QuiverMutationMult Max[0,Mat2[[i,k]]] Cvec2[[k]]],{i,m}],
   Table[If[i==k,-Nvec2[[i]]+Sum[Nvec2[[j]] $QuiverMutationMult Max[0,Mat2[[j,k]]],{j,m}],Nvec2[[i]]],{i,m}]}
];

MutateLeft[Mat_,Cvec_,Nvec_,klist_]:=Module[{m,Mat2,Cvec2,Nvec2,k},
  Which[Length[klist]>1,
    {Mat2,Cvec2,Nvec2}=MutateLeft[Mat,Cvec,Nvec,Drop[klist,-1]]; k=Last[klist];,
	Length[klist]==1,  {Mat2,Cvec2,Nvec2}={Mat,Cvec,Nvec}; k=klist[[1]],
    Length[klist]==0,  {Mat2,Cvec2,Nvec2}={Mat,Cvec,Nvec}; k=klist;
  ];
  m=Length[Mat2]; 
  {Table[If[(i==k)||(j==k),-Mat2[[i,j]],Mat2[[i,j]]+$QuiverMutationMult Max[0,Mat2[[i,k]] Mat2[[k,j]]] Sign[Mat2[[k,j]]]],{i,m},{j,m}],
   Table[If[i==k,-Cvec2[[i]],Cvec2[[i]]+$QuiverMutationMult Max[0,-Mat2[[i,k]]] Cvec2[[k]]],{i,m}],
   Table[If[i==k,-Nvec2[[i]]+Sum[Nvec2[[j]] $QuiverMutationMult Max[0,-Mat2[[j,k]]],{j,m}],Nvec2[[i]]],{i,m}]}
];

MutateRightOmS[Mat_,k_,f_]:=f/.OmS[Nvec_,y___]:>
     If[Nvec==Table[If[i==k,Nvec[[k]],0],{i,Length[Mat]}],OmS2[Nvec,y],
     OmS2[Table[If[i==k,-Nvec[[i]]
      +$QuiverMutationMult Sum[Nvec[[j]] Max[0,Mat[[j,k]]],{j,Length[Mat]}]
      -$QuiverMutationMult Max[0,Sum[Nvec[[j]]Mat[[j,k]],{j,Length[Mat]}]],Nvec[[i]]],
         {i,Length[Mat]}],y]];

OmSToOmS2[f_]:=f/. OmS[gam__]:>OmS2[gam];

MutateRightOmS2[Mat_,k_,f_]:=f/.OmS2[Nvec_,y___]:>
     If[Nvec==Table[If[i==k,Nvec[[k]],0],{i,Length[Mat]}],OmS[Nvec,y],
     OmS[Table[If[i==k,-Nvec[[i]]
      +$QuiverMutationMult Sum[Nvec[[j]] Max[0,Mat[[j,k]]],{j,Length[Mat]}]
      -$QuiverMutationMult Max[0,Sum[Nvec[[j]]Mat[[j,k]],{j,Length[Mat]}]],Nvec[[i]]],
         {i,Length[Mat]}],y]];

MutateLeftOmS[Mat_,k_,f_]:=f/.OmS[Nvec_,y___]:>
     If[Nvec==Table[If[i==k,Nvec[[k]],0],{i,Length[Mat]}],OmS2[Nvec,y],
     OmS2[Table[If[i==k,-Nvec[[i]]
      +$QuiverMutationMult Sum[Nvec[[j]] Max[0,-Mat[[j,k]]],{j,Length[Mat]}]
      -$QuiverMutationMult Max[0,-Sum[Nvec[[j]]Mat[[j,k]],{j,Length[Mat]}]],Nvec[[i]]],
         {i,Length[Mat]}],y]];

MutateLeftOmS2[Mat_,k_,f_]:=f/.OmS2[Nvec_,y___]:>
     If[Nvec==Table[If[i==k,Nvec[[k]],0],{i,Length[Mat]}],OmS[Nvec,y],
     OmS[Table[If[i==k,-Nvec[[i]]
      +$QuiverMutationMult Sum[Nvec[[j]] Max[0,-Mat[[j,k]]],{j,Length[Mat]}]
      -$QuiverMutationMult Max[0,-Sum[Nvec[[j]]Mat[[j,k]],{j,Length[Mat]}]],Nvec[[i]]],
         {i,Length[Mat]}],y]];

DropOmSNeg[f_]:= f /.{OmS[gam_,t___]:>0 /;Min[gam]<0, OmS2[gam_,t___]:>0 /;Min[gam]<0};

CompareDSZMatrices[Mat1_,Mat2_]:=Module[{LiPerm,Li},
Li={};
If[Length[Mat1]!=Length[Mat2],Print["CompareDSZMatrices: The two matrices do not have the same size !"];
{},
If[Sort[Tally[Flatten[Mat2]]]!=Sort[Tally[Flatten[Mat2]]],
Print["CompareDSZMatrices: The two matrices do not have the same unordered list of entries !"],
LiPerm=Permutations[Range[Length[Mat1]]];
Do[If[Mat1==Mat2[[LiPerm[[i]],LiPerm[[i]]]],AppendTo[Li,LiPerm[[i]]]],{i,Length[LiPerm]}]
]];
Li];


(* ::Section:: *)
(*Hua formula*)


PartitionWeight[pa_]:=Sum[i pa[[i]],{i,Length[pa]}];
PartitionPairing[pa1_,pa2_]:=Sum[Min[i,j]pa1[[i]]pa2[[j]],{i,Length[pa1]},{j,Length[pa2]}];
AllPartitions[d_]:=Module[{k},If[d==1,{{0},{1}},Drop[Union[Flatten[Table[If[Sum[i k[i],{i,d}]<=d,k/@Range[d],
          {}],##]&@@({k[#],0,d}&/@Range[d]),d-1]],1]]];
HuaTermMult[Mat_,ListPa_]:=Module[{i,j,k,l},Product[If[Mat[[k,l]]>0, 
    y^(2Mat[[k,l]] PartitionPairing[ListPa[[k]],ListPa[[l]]]),1]
    ,{k,Length[Mat]},{l,Length[Mat]}] Product[
    x[l]^(PartitionWeight[ListPa[[l]]])/y^(2PartitionPairing[ListPa[[l]],ListPa[[l]]])/Product[(1-y^(-2j)),{i,Length[ListPa[[l]]]},{j,ListPa[[l,i]]}],{l,Length[Mat]}]];
HuaFormula[Mat_,Nvec_]:=Module[{Li,HuaSum,LogHuaSum,t,k,m},
  Li=Table[AllPartitions[Nvec[[i]]],{i,Length[Nvec]}];
  HuaSum=Sum[HuaTermMult[Mat,Table[Li[[i,m[i]]],{i,Length[Mat]}]],##]&@@
              ({m[#],Length[Li[[#]]]}&/@Range[Length[Mat]]);
  LogHuaSum=Expand[Normal[Expand[Series[Log[HuaSum]/.x[i_]->t x[i],{t,0,Plus@@Nvec}]]
              /.{x[i_]^p_:>0/;p>Nvec[[i]]}]]/.{x[i_]^p_:>0/;p>Nvec[[i]]};
  Normal[ExpandAll[Simplify[Series[(y^2-1)Sum[MoebiusMu[k]/k 
         (LogHuaSum/.{x[i_]->x[i]^k,y->y^k,t->t^k}/.{x[i_]^p_:>0/;p>Nvec[[i]]}),{k,1,Max[Nvec]}],{t,0,Plus@@Nvec}]]]]
  /.{x[i_]^p_:>0/;p>Nvec[[i]]}/.t->1];


(* ::Section:: *)
(*Jeffrey-Kirwan residue formula*)


(*JKInitialize[Nvec_,JKFrozenCartan_]:=Module[{},
(* construct a Mask with False on entries which are decoupled, True otherwise *)
JKFrozenMask=Flatten[Table[Table[If[Length[Position[JKFrozenCartan,{i,j}]]>0,False,True],{j,Nvec[[i]]}],{i,Length[Nvec]}]];
(* construct list of Cartan variables for each node, except decoupled ones *)
JKFrozenRuleEuler=Table[u[JKFrozenCartan[[i,1]],JKFrozenCartan[[i,2]]]->0,{i,Length[JKFrozenCartan]}];
JKFrozenRuleRational=Table[u[JKFrozenCartan[[i,1]],JKFrozenCartan[[i,2]]]->1,{i,Length[JKFrozenCartan]}];
(* u[i,ii] is the ii-th Cartan associated the i-th node *)JKListuAll=Flatten[Table[u[i,ii],{i,Length[Nvec]},{ii,Nvec[[i]]}]];
JKListu=Pick[JKListuAll,JKFrozenMask];
(*JKListut=JKListu/.{u[i_,j_]:>ut[i,j]};*)
JKListut=Table[ut[i],{i,Length[JKListu]}];
]; *)

JKInitialize[Mat_,RMat_,Cvec_,Nvec_]:=Module[{LiCoor},
JKFrozenCartan={{1,1}};
   (* construct a Mask with False on entries which are decoupled, True otherwise *)
JKFrozenMask=Flatten[Table[Table[If[Length[Position[JKFrozenCartan,{i,j}]]>0,False,True],{j,Nvec[[i]]}],{i,Length[Nvec]}]];
(* construct list of Cartan variables for each node, except decoupled ones *)
JKFrozenRuleEuler=Table[u[JKFrozenCartan[[i,1]],JKFrozenCartan[[i,2]]]->0,{i,Length[JKFrozenCartan]}];
JKFrozenRuleRational=Table[u[JKFrozenCartan[[i,1]],JKFrozenCartan[[i,2]]]->1,{i,Length[JKFrozenCartan]}];
(* u[i,ii] is the ii-th Cartan associated the i-th node *)JKListuAll=Flatten[Table[u[i,ii],{i,Length[Nvec]},{ii,Nvec[[i]]}]];
JKListuDisplay=JKListuAll;
JKListu=Pick[JKListuAll,JKFrozenMask];
(*JKListut=JKListu/.{u[i_,j_]:>ut[i,j]};*)
JKListut=Table[ut[i],{i,Length[JKListu]}];
(* construct Charge Matrix *)
JKChargeMatrix=ChargeMatrixFromQuiver[Mat,RMat,Nvec];
(* Construct perturbed stability vector *) 
JKEta=Flatten[Table[Table[Cvec[[i]],{j,Nvec[[i]]}],{i,Length[Mat]}]]+
1/1000/$QuiverPerturb2 Sort[Table[Random[Integer,{1,1000}],{i,Plus@@Nvec}]];
LiCoor=Flatten[Table[{i-1,(Nvec[[i]]-j)*(1-i/Length[Nvec]/4)},{i,Length[Nvec]},{j,Nvec[[i]]}],1];
JKVertexCoordinates=Table[i->LiCoor[[i]],{i,Length[LiCoor]}];
JKVertexLabels=Table[i->JKListuDisplay[[i]],{i,Length[LiCoor]}];
];

JKToricInitialize[hMat_, fMat_, Cvec_, Nvec_, OptionalWeights_:{Sqrt[2],Sqrt[3]}] := 
  With[{framed = 
     If[fMat[[0]] === List, If[Length[Join@Join@fMat] > 0, True, False],
       False]}, 
   Module[{LiCoor}, 
    JKFrozenCartan = 
     If[framed, {{1, 
        1}}, {{Min[MapIndexed[If[#1 > 0, #2[[1]], Infinity] &, Nvec]],
         1}}];
    (*construct a Mask with False on entries which are decoupled,
    True otherwise*)
    JKFrozenMask = 
     Join[If[framed, {If[Length[Position[JKFrozenCartan, {1, 1}]] > 0,
          False, True]}, {}], 
      Flatten[Table[
        Table[If[
          Length[Position[
             JKFrozenCartan, {If[framed, i + 1, i], j}]] > 0, False, 
          True], {j, Nvec[[i]]}], {i, Length[Nvec]}]]];
    (*construct list of Cartan variables for each node,
    except decoupled ones*)
    JKFrozenRuleEuler = 
     Table[u[JKFrozenCartan[[i, 1]], JKFrozenCartan[[i, 2]]] -> 0, {i,
        Length[JKFrozenCartan]}];
    JKFrozenRuleRational = 
     Table[u[JKFrozenCartan[[i, 1]], JKFrozenCartan[[i, 2]]] -> 1, {i,
        Length[JKFrozenCartan]}];
    (*u[i,ii] is the ii-th Cartan associated the i-th node*)
    JKListuAll = 
     Join[If[framed, {u[1, 1]}, {}], 
      Flatten[Table[
        u[If[framed, i + 1, i], ii], {i, Length[Nvec]}, {ii, Nvec[[i]]}]]];
    JKListuDisplay = JKListuAll;
    JKListu = Pick[JKListuAll, JKFrozenMask];
    (*JKListut=JKListu/.{u[i_,j_]:>ut[i,j]};*)
    JKListut = Table[ut[i], {i, Length[JKListu]}];
    (*construct Charge Matrix*)
    JKChargeMatrix = ChargeMatrixFromToricQuiver[hMat, fMat, Nvec,OptionalWeights];
    (*Construct perturbed stability vector*)
    JKEta = Join[
       If[framed, {If[Length[Cvec] == Length[Nvec], -Total[Cvec*Nvec],
           Cvec[[1]]]}, {}], 
       Flatten[Table[
         Table[If[Length[Cvec] == Length[Nvec], Cvec[[i]], 
           Cvec[[i + 1]]], {j, Nvec[[i]]}], {i, Length[Nvec]}]]] + 
      1/1000/$QuiverPerturb2 Sort[
        Table[Random[Integer, {1, 1000}], {i, 
          Plus @@ Join[If[framed, {1}, {}], Nvec]}]];
    LiCoor = 
     Join[If[framed, {{0, 0}}, {}], 
      Flatten[Table[{i, (Nvec[[i]] - j)*(1 - i/Length[Nvec]/4)}, {i, 
         Length[Nvec]}, {j, Nvec[[i]]}], 1]];
    JKVertexCoordinates = Table[i -> LiCoor[[i]], {i, Length[LiCoor]}];
    JKVertexLabels = 
     Table[i -> JKListuDisplay[[i]], {i, Length[LiCoor]}];
]];

UpdateJKList[Nvec_]:=JKListuAll=Flatten[Table[u[i, ii], {i, Length[Nvec]}, {ii, Nvec[[i]]}]];

EtaVectorFromEtas[atomTypeList_, etas_, Nvec_] := 
  Module[{eta = Array[etas[[#, 1 ;; Nvec[[#]]]] &, Length[Nvec]]},
   With[{flateta = (type |-> 
         With[{param = eta[[type, 1]]}, 
          eta[[type]] = Drop[eta[[type]], 1]; param]) /@ atomTypeList},
    flateta - Total[flateta]/Length[flateta]
]];

FlagResidue[Integrand_, positions_, order_, correspondence_] := 
  Module[{result = 
     Integrand /. {correspondence[[order[[1]]]] -> 
        positions[[order[[1]]]]}},
   Array[(result = 
       ResidueFast[
        result, {correspondence[[order[[# + 1]]]], 
         positions[[order[[# + 1]]]]}]) &, Length[order] - 1]; result
];

JKPotentialDegree[hMat_, Potential_] :=
  If[Or[Potential[[0]] === Integer, Potential[[0]] === Symbol],
   Potential,
   If[Or[Potential[[0]] === Times,
     Potential[[0]] === NonCommutativeMultiply],
    Total[Part @@ (Join[{hMat}, List @@ #]) & /@ List @@ Potential],
    Total[Part @@ (Join[{hMat}, List @@ #]) & /@ List @@ Potential[[1]]]]];

JKLinearIntegrandData[hMat_, Potential_, Nvec_, mode_: "Euler", hrule_: {h1-> Subscript[t,1], h2 -> Subscript[t,2], h3 -> y}] :=
(* Integrand data is of the form {prefactor, variables, const, vector, power} where const, vector and power are lists where each entry corresponds to a factor in the integrand of the form (const + vector.variables)^power *)
  JKLinearIntegrandData[hMat, Potential, Nvec, mode, hrule] =
  With[{vars = Flatten[Table[u[n, i], {n, Length[Nvec]}, {i, Nvec[[n]]}]]}, 
  Module[{d, heights, facs, const},
  d = JKPotentialDegree[hMat, Potential];
   facs = Reap[
      Switch[mode, "Euler",
       const = d^(1-Total[Nvec]);
       Do[If[i != j, Sow[{u[nn, i] - u[nn, j], 1}]; Sow[{u[nn, j] - u[nn, i] - d, -1}]],
        {nn, Length[Nvec]}, {i, Nvec[[nn]]}, {j, Nvec[[nn]]}];
       Do[With[{hh = hMat[[a, b, nn]]},
         Sow[{d - hh + u[a, ttt] - u[b, hhh], 1}]; Sow[{hh + u[b, hhh] - u[a, ttt], -1}]],
        {a, Length[hMat]}, {b, Length[hMat]}, {nn, Length[hMat[[a, b]]]}, {ttt, Nvec[[a]]}, {hhh, Nvec[[b]]}],
       "ChiY",
       d = LinearToMultiplicativeWeight[d, hrule]; heights = LinearToMultiplicativeWeight[hMat, hrule];
       const = (d - d^(-1))^(1-Total[Nvec]);
       Do[If[i != j, Sow[{u[nn, i] - u[nn, j], 1}]; Sow[{d^(-1) u[nn, j] - d u[nn, i], -1}]],
        {nn, Length[Nvec]}, {i, Nvec[[nn]]}, {j, Nvec[[nn]]}];
       Do[With[{hh = heights[[a, b, nn]]},
         Sow[{d hh^(-2) u[a, ttt] - u[b, hhh] d^(-1), 1}]; Sow[{u[b, hhh] - u[a, ttt] hh^(-2), -1}]],
        {a, Length[hMat]}, {b, Length[hMat]}, {nn, Length[hMat[[a, b]]]}, {ttt, Nvec[[a]]}, {hhh, Nvec[[b]]}],
        "Elliptic",
        const = (2 Pi Eta^3 z/Theta[d z])^(Total[Nvec] - 1);
       Do[If[i != j, Sow[{u[nn, i] - u[nn, j], 1}]; Sow[{u[nn, j] - u[nn, i] - d, -1}]],
        {nn, Length[Nvec]}, {i, Nvec[[nn]]}, {j, Nvec[[nn]]}];
       Do[With[{hh = hMat[[a, b, nn]]},
         Sow[{d - hh + u[a, ttt] - u[b, hhh], 1}]; Sow[{hh + u[b, hhh] - u[a, ttt], -1}]],
        {a, Length[hMat]}, {b, Length[hMat]}, {nn, Length[hMat[[a, b]]]}, {ttt, Nvec[[a]]}, {hhh, Nvec[[b]]}],
        _, Message[JKResidue::UnknownMode]]][[2]];
   facs = If[facs === {}, {}, facs[[1]]];
   {const, vars,
    facs[[All, 1]] /. Thread[vars -> 0],
    Table[D[f[[1]], v], {f, facs}, {v, vars}],
    facs[[All, 2]]}
]];

ZEuler[ChargeMatrix_,Nvec_]:= (UpdateJKList[Nvec];1/Product[Nvec[[i]]!,{i,Length[Nvec]}]Product[If[ii==jj,1,-(u[i,ii]-u[i,jj])/ (u[i,ii]-u[i,jj]-1 )],{i,Length[Nvec]},{ii,Nvec[[i]]},{jj,Nvec[[i]]}]Product[(-((Sum[ChargeMatrix[[i,j]]JKListuAll[[j]],{j,Length[JKListuAll]}]+(ChargeMatrix[[i,-2]]/2-1)))/((Sum[ChargeMatrix[[i,j]]JKListuAll[[j]],{j,Length[JKListuAll]}]+ ChargeMatrix[[i,-2]]/2)))^ChargeMatrix[[i,-1]],{i,Length[ChargeMatrix]}]);

ZRational[ChargeMatrix_,Nvec_]:=(UpdateJKList[Nvec];1/Product[Nvec[[i]]!,{i,Length[Nvec]}]/Product[u[i,ii],{i,Length[Nvec]},{ii,Nvec[[i]]}]Factor[Product[If[ii==jj,1,(-y(u[i,ii]-u[i,jj])/(u[i,ii]-y^2 u[i,jj]))],{i,Length[Nvec]},{ii,Nvec[[i]]},{jj,Nvec[[i]]}]Product[(-1/y(Times@@(JKListuAll^(Drop[ChargeMatrix[[i]],-2])) - y^(2-ChargeMatrix[[i,-2]]))/(Times@@(JKListuAll^(Drop[ChargeMatrix[[i]],-2])) -y^(-ChargeMatrix[[i,-2]])))^ChargeMatrix[[i,-1]],{i,Length[ChargeMatrix]}]]/(y-1/y)^(Plus@@Nvec-Length[JKFrozenCartan])); 

ZTrig[ChargeMatrix_,Nvec_]:= (UpdateJKList[Nvec];(2Pi I z)^(Plus@@Nvec-Length[JKFrozenCartan])/Product[Nvec[[i]]!,{i,Length[Nvec]}]Product[If[ii==jj,1,(-(Exp[Pi I z(u[i,ii]-u[i,jj])]-Exp[-Pi I z(u[i,ii]-u[i,jj])])/(Exp[Pi I z(u[i,ii]-u[i,jj]-1 )]-Exp[-Pi I z(u[i,ii]-u[i,jj]-1)]))],{i,Length[Nvec]},{ii,Nvec[[i]]},{jj,Nvec[[i]]}]Product[(-((Exp[Pi I z(Sum[ChargeMatrix[[i,j]]JKListuAll[[j]],{j,Length[JKListuAll]}]+(ChargeMatrix[[i,-2]]/2-1))]-Exp[-Pi I z(Sum[ChargeMatrix[[i,j]]JKListuAll[[j]],{j,Length[JKListuAll]}]+(ChargeMatrix[[i,-2]]/2-1))])/((Exp[Pi I z(Sum[ChargeMatrix[[i,j]]JKListuAll[[j]],{j,Length[JKListuAll]}]+ ChargeMatrix[[i,-2]]/2)]-Exp[-Pi I z(Sum[ChargeMatrix[[i,j]]JKListuAll[[j]],{j,Length[JKListuAll]}]+ ChargeMatrix[[i,-2]]/2)]))))^ChargeMatrix[[i,-1]],{i,Length[ChargeMatrix]}]/(Exp[Pi I z]-Exp[-Pi I z])^(Plus@@Nvec-Length[JKFrozenCartan]));

ZElliptic[ChargeMatrix_,Nvec_]:= (UpdateJKList[Nvec];(2Pi Eta^3 z/Theta[z])^(Plus@@Nvec-Length[JKFrozenCartan])/Product[Nvec[[i]]!,{i,Length[Nvec]}]Product[If[ii==jj,1,-Theta[z(u[i,ii]-u[i,jj])]/Theta[z(u[i,ii]-u[i,jj]-1)]
],{i,Length[Nvec]},{ii,Nvec[[i]]},{jj,Nvec[[i]]}]Product[
(- Theta[z(Sum[ChargeMatrix[[i,j]]JKListuAll[[j]],{j,Length[JKListuAll]}]+(ChargeMatrix[[i,-2]]/2-1))]/Theta[z(Sum[ChargeMatrix[[i,j]]JKListuAll[[j]],{j,Length[JKListuAll]}]+ ChargeMatrix[[i,-2]]/2)])^ChargeMatrix[[i,-1]],{i,Length[ChargeMatrix]}]);

ZEulerFromQuiver[hMat_, Potential_, Ndim_] := With[
   {d = If[Or[Potential[[0]] === Integer, Potential[[0]] === Symbol], 
      Potential, 
      If[Or[Potential[[0]] === Times, 
        Potential[[0]] === NonCommutativeMultiply], 
       Total[Part @@ (Join[{hMat}, List @@ #]) & /@ List @@ Potential],
        Total[Part @@ (Join[{hMat}, List @@ #]) & /@ 
         List @@ Potential[[1]]]]]},
   (1/d)^(Total[Ndim] - 1) 
    Times @@ 
     Flatten[Array[
       n |-> Array[
         i |-> Array[
           j |-> If[i == j, 
             1, (u[n, j] - u[n, i])/(d + u[n, i] - u[n, j])], Ndim[[n]]],
          Ndim[[n]]], Length[Ndim]]] Times @@ 
     Flatten[Array[
       a |-> Array[
         b |-> Array[
           n |-> Array[
             t |-> Array[
               h |-> (d - hMat[[a, b, n]] + u[a, t] - 
                   u[b, h])/(hMat[[a, b, n]] + u[b, h] - u[a, t]), 
               Ndim[[b]]], Ndim[[a]]], Length[hMat[[a, b]]]], 
         Length[hMat]], Length[hMat]]]
];

ZRatFromQuiver[hMat_, Potential_, Ndim_] := With[
  {hrule = Array[(Symbol["h" <> ToString[#]] -> Log[y, Symbol["y" <> ToString[#]]]) &, 3]},
   {d = If[Or[Potential[[0]] === Integer, Potential[[0]] === Symbol], 
      Potential, 
      If[Or[Potential[[0]] === Times, 
        Potential[[0]] === NonCommutativeMultiply], 
       Total[Part @@ (Join[{hMat}, List @@ #]) & /@ List @@ Potential],
        Total[Part @@ (Join[{hMat}, List @@ #]) & /@ 
         List @@ Potential[[1]]]]]/.hrule,
    heights = hMat/.hrule },
   (1/(y^d - y^(-d)))^(Total[Ndim] - 1) 
    Times @@ 
     Flatten[Array[
       n |-> Array[
         i |-> Array[
           j |-> If[i == j, 
             1, (u[n, j] - u[n, i])/(y^d u[n, i] - y^(-d) u[n, j])], 
           Ndim[[n]]], Ndim[[n]]], Length[Ndim]]] Times @@ 
     Flatten[Array[
       a |-> Array[
         b |-> Array[
           n |-> Array[
             t |-> Array[
               h |-> (y^(d - 2 heights[[a, b, n]]) u[a, t] - 
                   u[b, h] y^(-d))/(u[b, h] - 
                   u[a, t] y^(-2 heights[[a, b, n]])), Ndim[[b]]], 
             Ndim[[a]]], Length[hMat[[a, b]]]], Length[hMat]], 
       Length[hMat]]]
];

ZEllipticFromQuiver[hMat_, Potential_, Ndim_] := With[
  {d = If[Or[Potential[[0]] === Integer, Potential[[0]] === Symbol], 
      Potential, 
      If[Or[Potential[[0]] === Times, 
        Potential[[0]] === NonCommutativeMultiply], 
       Total[Part @@ (Join[{hMat}, List @@ #]) & /@ List @@ Potential],
        Total[Part @@ (Join[{hMat}, List @@ #]) & /@ 
         List @@ Potential[[1]]]]]}, (2 Pi Eta^3 z/Theta[d z])^(Total[
        Ndim] - 1) Times @@ 
     Flatten[Array[
       n |-> Array[
         i |-> Array[
           j |-> If[i == j, 1, 
             Theta[z (u[n, j] - u[n, i])]/
              Theta[z (d + u[n, i] - u[n, j])]], Ndim[[n]]], Ndim[[n]]],
        Length[Ndim]]] Times @@ 
     Flatten[Array[
       a |-> Array[
         b |-> Array[
           n |-> Array[
             t |-> Array[
               h |-> Theta[z (d - hMat[[a, b, n]] + u[a, t] - u[b, h])]/
                 Theta[z (hMat[[a, b, n]] + u[b, h] - u[a, t])], 
               Ndim[[b]]], Ndim[[a]]], Length[hMat[[a, b]]]], 
         Length[hMat]], Length[hMat]]]
];

ZEulerPartial[ChargeMatrix_,Nvec_,ListPerm_]:= (UpdateJKList[Nvec];Product[ 
If[Length[ListPerm[[i]]]>0,
(* for split nodes *) 
Signature[ListPerm[[i]]]/Product[(u[i,ii]-u[i,ListPerm[[i,ii]]]+1),{ii,Nvec[[i]]}]
,(* for unsplit nodes *)
Product[If[ii==jj,1,-(u[i,ii]-u[i,jj])/ (u[i,ii]-u[i,jj]-1 )],{ii,Nvec[[i]]},{jj,Nvec[[i]]}]]/(Nvec[[i]]!),{i,Length[ListPerm]}]Product[(-((Sum[ChargeMatrix[[i,j]]JKListuAll[[j]],{j,Length[JKListuAll]}]+(ChargeMatrix[[i,-2]]/2-1)))/((Sum[ChargeMatrix[[i,j]]JKListuAll[[j]],{j,Length[JKListuAll]}]+ ChargeMatrix[[i,-2]]/2)))^ChargeMatrix[[i,-1]],{i,Length[ChargeMatrix]}]) ;

ZRationalPartial[ChargeMatrix_,Nvec_,ListPerm_]:=(UpdateJKList[Nvec];Factor[Product[
If[Length[ListPerm[[i]]]>0,
(* for split nodes *) 
 (1-y^2)^Length[ListPerm[[i]]] Signature[ListPerm[[i]]]/
Product[u[i,ii]-y^2 u[i,ListPerm[[i,ii]]],{ii,Nvec[[i]]}],
(* for unsplit nodes *) 
1/Product[u[i,ii],{ii,Nvec[[i]]}]Product[If[ii==jj,1,(-y(u[i,ii]-u[i,jj])/(u[i,ii]-y^2 u[i,jj]))],{ii,Nvec[[i]]},{jj,Nvec[[i]]}]
]1/(Nvec[[i]]!),{i,Length[ListPerm]}]Product[(-1/y(Times@@(JKListuAll^(Drop[ChargeMatrix[[i]],-2])) - y^(2-ChargeMatrix[[i,-2]]))/(Times@@(JKListuAll^(Drop[ChargeMatrix[[i]],-2])) -y^(-ChargeMatrix[[i,-2]])))^ChargeMatrix[[i,-1]],{i,Length[ChargeMatrix]}]/(y-1/y)^(Plus@@Nvec-Length[JKFrozenCartan])]); 

ZTrigPartial[ChargeMatrix_,Nvec_,ListPerm_]:=(UpdateJKList[Nvec];(2Pi I z)^(Plus@@Nvec-Length[JKFrozenCartan])Product[
If[Length[ListPerm[[i]]]>0,
(* for split nodes *) 
(-(Exp[I Pi z]-Exp[-I Pi z])/2/I)^Length[ListPerm[[i]]]Signature[ListPerm[[i]]]Product[2I/(Exp[Pi I z(u[i,ii]-u[i,ListPerm[[i,ii]]]-1)]-Exp[-Pi I z(u[i,ii]-u[i,ListPerm[[i,ii]]]-1)]),{ii,Length[ListPerm[[i]]]}],
Product[If[ii==jj,1,(-(Exp[Pi I z(u[i,ii]-u[i,jj])]-Exp[-Pi I z(u[i,ii]-u[i,jj])])/(Exp[Pi I z(u[i,ii]-u[i,jj]-1 )]-Exp[-Pi I z(u[i,ii]-u[i,jj]-1)]))],{i,Length[Nvec]},{ii,Nvec[[i]]},{jj,Nvec[[i]]}]
]/Nvec[[i]]!,{i,Length[Nvec]}]Product[(-((Exp[Pi I z(Sum[ChargeMatrix[[i,j]]JKListuAll[[j]],{j,Length[JKListuAll]}]+(ChargeMatrix[[i,-2]]/2-1))]-Exp[-Pi I z(Sum[ChargeMatrix[[i,j]]JKListuAll[[j]],{j,Length[JKListuAll]}]+(ChargeMatrix[[i,-2]]/2-1))])/((Exp[Pi I z(Sum[ChargeMatrix[[i,j]]JKListuAll[[j]],{j,Length[JKListuAll]}]+ ChargeMatrix[[i,-2]]/2)]-Exp[-Pi I z(Sum[ChargeMatrix[[i,j]]JKListuAll[[j]],{j,Length[JKListuAll]}]+ ChargeMatrix[[i,-2]]/2)]))))^ChargeMatrix[[i,-1]],{i,Length[ChargeMatrix]}]/(Exp[Pi I z]-Exp[-Pi I z])^(Plus@@Nvec-Length[JKFrozenCartan]));

ZEllipticPartial[ChargeMatrix_,Nvec_,ListPerm_]:=(UpdateJKList[Nvec];(2Pi Eta^3 z/Theta[z])^(Plus@@Nvec-Length[JKFrozenCartan])
   Product[If[Length[ListPerm[[i]]]>0,
(* for split nodes *)
(-Theta[z]/2)^Nvec[[i]]   Signature[ListPerm[[i]]]
      Product[2/Theta[z( u[i,ii]-u[i,ListPerm[[i,ii]]]-1)] ,{ii,Nvec[[i]]}],
(* for unsplit nodes *)
Product[If[ii==jj,1,-Theta[z(u[i,ii]-u[i,jj])]/Theta[z(u[i,ii]-u[i,jj]-1)]],{ii,Nvec[[i]]},{jj,Nvec[[i]]}]
]/Nvec[[i]]!,{i,Length[Nvec]}]  
Product[
(-Theta[z(Sum[ChargeMatrix[[i,j]]JKListuAll[[j]],{j,Length[JKListuAll]}]+(ChargeMatrix[[i,-2]]/2-1))]/Theta[z (Sum[ChargeMatrix[[i,j]]JKListuAll[[j]],{j,Length[JKListuAll]}]+ ChargeMatrix[[i,-2]]/2)])^ChargeMatrix[[i,-1]]
     ,{i,Length[ChargeMatrix]}]);
     
JKResidueRational[StableFlag_,ZRational_]:=Module[{Inter,QT,QTi,Ksign,QTu,QTut,repu,gt,i,j},
(* StableFlag is a list  {inter,{hyperplanes},QT,Kab} *)
Inter=StableFlag[[1]];
  QT=StableFlag[[3]]; QTi=Inverse[QT];
  Ksign=Sign[Det[StableFlag[[4]]]];
  QTut=y^(2 Inter)(*Exp[2Pi I Inter/.z->0]*) Table[Product[ JKListut[[j]]^QTi[[i,j]],{j,Length[JKListut]}],{i,Length[JKListut]}];
repu=Table[JKListu[[i]]->QTut[[i]],{i,Length[JKListu]}];
gt=Factor[(ZRational/.repu) ((Product[JKListu[[i]],{i,Length[JKListu]}]/.repu)/Product[JKListut[[i]],{i,Length[JKListut]}])/ Det[QT]/.JKFrozenRuleRational];
 If[$QuiverVerbose,PrintTemporary["JKResidueRational: Step ",Dynamic[i],"/",Length[JKListut]]];
 Do[
gt=ResidueFast[gt,{JKListut[[i]],1}],{i,Length[JKListut]}];
 Ksign  gt];

JKResidueTrig[StableFlag_,ZTrig_]:=Module[{QT,repu,gt,i,j}, 
Print[StableFlag,ZTrig];
QT=StableFlag[[3]];
repu=Table[JKListu[[i]]->(Inverse[QT] . JKListut+StableFlag[[1]])[[i]],{i,Length[JKListu]}];
gt=(ZTrig/.repu)/Det[QT] /.JKFrozenRuleEuler;
If[$QuiverVerbose,PrintTemporary["JKResidueTrig: Step ",Dynamic[i],"/",Length[JKListut]]];
Do[
gt=ResidueFast[gt,{JKListut[[i]], 0}],{i,Length[JKListut]}];
Sign[Det[StableFlag[[4]]]] gt];

(* one multiplicity-1 hyperplane for each chiral multiplet; RMat[[i,j]] is now a vector *)
ChargeMatrixFromQuiver[Mat_,RMat_,Nvec_]:=Select[Flatten[ 
Table[If[Mat[[i,j]]>0,If[Length[RMat[[i,j]]]==0,Flatten[Table[Flatten[{LegCharge[Nvec,{i,ii},{j,jj}],RMat[[i,j]],Mat[[i,j]]}],{ii,Nvec[[i]]},{jj,Nvec[[j]]}],1],
Flatten[Table[Flatten[{LegCharge[Nvec,{i,ii},{j,jj}],RMat[[i,j,k]],1}],{ii,Nvec[[i]]},{jj,Nvec[[j]]},{k,Mat[[i,j]]}],2]],{}],{i,Length[Mat]},{j,Length[Mat]}] ,2],Length[#]>0&];

ChargeMatrixFromToricQuiver[hhMat_, ffMat_, Nvec_, OptionalWeights_:{Sqrt[2],Sqrt[3]}] :=
  With[{hMat=hhMat /. {h1 -> OptionalWeights[[1]], h2 -> OptionalWeights[[2]], h3 -> 2}},
  {fMat = If[ffMat[[0]] === List, 
      ffMat, {Array[{} &, Length[hMat]], Array[{} &, Length[hMat]]}]},
   With[{fCharges = Select[Join[
        Flatten[
         Table[If[Length[fMat[[1, i]]] == 0, {}, 
           Table[Flatten[
             Join[{-1}, {LegCharge[Nvec, {i, ii}, {0, 0}], w, 
               1}]], {ii, Nvec[[i]]}, {w, fMat[[1, i]]}]], {i, 
           Length[hMat]}], 2],
        Flatten[
         Table[If[Length[fMat[[2, i]]] == 0, {}, 
           Table[Flatten[
             Join[{1}, {LegCharge[Nvec, {0, 0}, {i, ii}], w, 
               1}]], {ii, Nvec[[i]]}, {w, fMat[[2, i]]}]], {i, 
           Length[hMat]}], 2]
        ], Length[#] > 0 &]},
    Join[fCharges, 
     Select[Flatten[
       Table[If[Length[hMat[[i, j]]] > 0, 
         Flatten[Table[
           Flatten[Join[
             If[Length[fCharges] > 0, {0}, {}], {LegCharge[
               Nvec, {j, jj}, {i, ii}], w, 1}]], {ii, Nvec[[i]]}, {jj,
             Nvec[[j]]}, {w, hMat[[i, j]]}], 2], {}], {i, 
         Length[hMat]}, {j, Length[hMat]}], 2], Length[#] > 0 &]]]];

CompleteChargeMatrix[ChargeMatrix_,Nvec_]:= Select[Flatten[
{{ChargeMatrix},Flatten[Table[Map[Flatten,{{LegCharge[Nvec,{i,ii},{i,jj}],-2,1},{LegCharge[Nvec,{i,jj},{i,ii}],-2,1}}],{i,Length[Nvec]},{ii,Nvec[[i]]},{jj,ii+1,Nvec[[i]]}],2]},2],Length[#]>0&];

CompleteChargeNumMatrix[ChargeMatrix_,Nvec_]:= Select[Flatten[
{{ChargeMatrix},Flatten[Table[Map[Flatten,{{LegCharge[Nvec,{i,ii},{i,jj}],0,1},{LegCharge[Nvec,{i,jj},{i,ii}],0,1}}],{i,Length[Nvec]},{ii,Nvec[[i]]},{jj,ii+1,Nvec[[i]]}],2]},2],Length[#]>0&];

PartialChargeMatrix[ChargeMatrix_,Nvec_,perm_]:= 
Join@@Flatten[{{ChargeMatrix},
(* for each node, add vector multiplet charges: *)
Select[Table[
If[Length[perm[[i]]]==0,
(* in absence of perm for node i, include all vectors, R-charge=-2 *)Flatten[Table[{Flatten[{LegCharge[Nvec,{i,ii},{i,jj}],-2,1}],Flatten[{LegCharge[Nvec,{i,jj},{i,ii}],-2,1}]},{ii,Nvec[[i]]},{jj,ii+1,Nvec[[i]]}],2]
,
(* if a perm for node i is specified, only consecutive vectors *)
Select[Table[If[perm[[i,ii]]==ii,{},Flatten[{LegCharge[Nvec,{i,ii},{i,perm[[i,ii]]}],-2,1}]],{ii,Nvec[[i]]}],Length[#]>0&]],{i,Length[Nvec]}],Length[#]>0&]
},1];

PartialChargeNumMatrix[ChargeMatrix_,Nvec_,perm_]:= 
Join@@Flatten[{{ChargeMatrix},
(* for each node, add vector multiplet charges: *)
Select[Table[
If[Length[perm[[i]]]==0,
(* in absence of perm for node i, include all vectors, R-charge=0  *)Flatten[Table[{Flatten[{LegCharge[Nvec,{i,ii},{i,jj}],0,1}],Flatten[{LegCharge[Nvec,{i,jj},{i,ii}],0,1}]},{ii,Nvec[[i]]},{jj,ii+1,Nvec[[i]]}],2]
,
(* if a perm for node i is specified, no numerator *)
{}],{i,Length[Nvec]}],Length[#]>0&]
},1];
LegCharge[Nvec_,{i_,ii_},{j_,jj_}]:=Module[{k,kk},Flatten[Table[If[{k,kk}=={i,ii},1,If[{k,kk}=={j,jj},-1,0]],{k,Length[Nvec]},{kk,Nvec[[k]]}]]];

TrimChargeTable[Sing_]:=Map[Pick[#,Flatten[{JKFrozenMask,False,False}]]&,Sing];
(* two flags are equivalent if Q2.Inverse[Q1] is lower triangular *)

FindIntersection[Sing_]:=Module[{QT,Rvec,i,d,so0,so1},
  QT=TrimChargeTable[Sing];
  d=Abs[Det[QT]];
  Rvec=Table[Sing[[i,-2]],{i,Length[Sing]}];
  If[d==0,(*Print["Degenerate intersection"];*)
   {},
  If[d==1,
  (JKListu/.Solve[QT . JKListu+Rvec/2==0,JKListu])
  ,Print["Two hyperplanes intersect more than once !"];
 (* inhomogenous solution *)
  so0=Solve[QT . JKListu+Rvec/2==0,JKListu];
 (* homogeneous solution mod Det *)
so1=Select[Flatten[Table[If[Mod[QT . JKListu,d]==ConstantArray[0,Length[JKListu]],JKListu,{}],##]&@@Table[{JKListu[[i]],0,d-1},{i,Length[JKListu]}],Length[JKListu]-1],Length[#]>0&];
Flatten[Table[(JKListu/.so0[[1]])+(so1[[i]]+tau so1[[j]])/d,{i,Length[so1]},{j,Length[so1]}],1]]
]];

FlagToHyperplanes[Sing_]:=Module[{QT,Rvec},
Rvec=Table[Sing[[i,-2]],{i,Length[Sing]}];
QT=Map[Drop[#,-2]&,Sing];
QT . JKListuDisplay+ Rvec/2];

PartitionToPermutation[pa_]:=Module[{perm={},i=1,ta,mul},Do[AppendTo[perm,Range[i,i+pa[[j]]-1]];i=i+pa[[j]],{j,Length[pa]}];
 PermutationList[Cycles[perm],Plus@@pa]];

(* reverse operation *)
PermutationToPartition[perm_]:=Module[{li},
li=Map[Length,List@@PermutationCycles[perm][[1]]];
Join[li,ConstantArray[1,Length[perm]-Plus@@li]]
];

AbelianSubQuiver[Mat_,RMat_,Cvec_,Nvec_,perm_]:=Module[{Li},
Li=Map[PermutationToPartition,perm];
SubDSZ[Mat,RMat,Cvec,Flatten[Table[ArrayPad[{Li[[i,j]]},{i-1,Length[Nvec]-i}],{i,Length[Li]},{j,Length[Li[[i]]]}],1]]
];

(* symmetry factor for a given cycle shape *)
PartitionMultiplicity[pa_]:=Module[{ta=Tally[pa]},Factorial[Plus@@pa]/Product[ta[[i,1]]^ta[[i,2]] ta[[i,2]]!,{i,Length[ta]}]];

(* Constructs list of partitions at each node, represented by standard permutation, along with multiplicity *)
ListPermutationsWithMultiplicity[Nvec_]:=Module[{ListPermEachNode,ListPm,k,JKListAllPerms},ListPermEachNode=Table[Map[PartitionToPermutation,IntegerPartitions[Nvec[[i]]]],{i,Length[Nvec]}];
JKListAllPerms=Flatten[Table[ListPm[#,k[#]]& /@Range[Length[Nvec]],##]& @@({k[#],1,Length[ListPermEachNode[[#]]]}&/@Range[Length[Nvec]]),Length[Nvec]-1]/.ListPm[i_,j_]:>ListPermEachNode[[i,j]];
Table[{JKListAllPerms[[i]],Product[PartitionMultiplicity[PermutationToPartition[JKListAllPerms[[i,j]]]],{j,Length[JKListAllPerms[[i]]]}]},{i,Length[JKListAllPerms]}]
];

ListHyperplanesIntersectingAt[ListSings_,Inter_]:=ListSings[[Position[ListSings,Inter,2][[1,1]],2]];

TestProjectiveIntersection[ListSings_,Inter_]:=Module[{QT},
QT=TrimChargeTable[ListHyperplanesIntersectingAt[ListSings,Inter]];
If[Length[FindInstance[Min[QT . JKListu]>0,JKListu]]==0,False,True]];

(* collect hyperplanes which intersect at the point Inter *)
CollectHyperplanes[ListInterrplets_,Inter_]:=Module[{Li,ListInter},
ListInter=First[Transpose[ListInterrplets]];
Li=Flatten[Transpose[Position[ListInter,Inter]][[1]]];
Union[Flatten[Table[ListInterrplets[[Li[[i]],2]],{i,Length[Li]}],1]]
];

SameFlagQ[Q1_,Q2_]:=Module[{i,j,Q3},Q3=Q2 . Inverse[Q1];Union[Flatten[Table[Q3[[i,j]],{i,1,Length[Q3]-1},{j,i+1,Length[Q3]}]]]]=={0};

FindSingularities[ChargeMatrix_]:=Module[{Listrplets,ListInterrplets,ListInterDistinct,ListSings},
If[Length[ChargeMatrix]>0,(* list of all r-plets of hyperplanes *)
Listrplets=Subsets[ChargeMatrix,{Length[ChargeMatrix[[1]]]-2-Length[JKFrozenCartan]}];
ListInterrplets=Select[Table[{FindIntersection[Listrplets[[l]]],Listrplets[[l]]},{l,Length[Listrplets]}],Length[#[[1]]]>0&];
  (* extract distinct intersection points *)
ListInterDistinct=DeleteDuplicates[Flatten[First[Transpose[ListInterrplets]],1]];
(* list all distinct intersections along with hyperplanes meeting at that point *)
ListSings=Table[{ListInterDistinct[[i]],CollectHyperplanes[ListInterrplets,ListInterDistinct[[i]]]},{i,Length[ListInterDistinct]}],{}]
(*PrintTemporary[Length[ListSings]," distinct intersections"];*)
];

FindStableFlags[Inter_,ListHyper_,Nvec_,Etavec_]:=
(* produce list of inter, hyperplanes, F, kappa matrices *)Module[{ListSubsets,ListFlags,ListStableFlags,ListCharges,QT,KTab},
ListCharges=TrimChargeTable[ListHyper];
(* produce the list of unordered r-tuplets *)ListSubsets=Subsets[ListHyper,{Plus@@Nvec-Length[JKFrozenCartan]}];
     ListStableFlags=
     Select[Flatten[Table[
        If[Det[TrimChargeTable[ListSubsets[[k]]]]==0,{},
      (* construct all ordered r-tuplet *)
        ListFlags=Permutations[ListSubsets[[k]]];
Select[Table[
QT=TrimChargeTable[ListFlags[[j]]];
KTab=Table[Sum[If[MatrixRank[Flatten[{Take[QT,r],{ListCharges[[i]]}},1]]==r,(* charge belongs to r-th graded component *) ListCharges[[i]],ConstantArray[0,Length[QT]]],{i,Length[ListCharges]}],{r,Length[QT]}];
If[Det[KTab]!=0,
 If[Min[Pick[Etavec,JKFrozenMask] . Inverse[KTab]]>=0,
{Inter,ListFlags[[j]],QT,KTab},{}],{}],
{j,Length[ListFlags]}], Length[#]>0&]],
{k,Length[ListSubsets]}],1], Length[#]>0&];
DeleteDuplicates[ListStableFlags,SameFlagQ[#1[[3]],#2[[3]]]&]
];

TestStableFlag[ListHyper_,Flag_,Etavec_]:=Module[{QT,ListCharges,KTab},
QT=TrimChargeTable[Flag];
ListCharges=TrimChargeTable[ListHyper];
(*Print["Testing stability of ",Flag," ,QT=",QT," ,List=",ListCharges];*)
(* construct the kappa matrix *) 
KTab=Table[Sum[If[MatrixRank[Flatten[{Take[QT,r],{ListCharges[[i]]}},1]]==r,(* charge belongs to r-th graded component *) ListCharges[[i]],ConstantArray[0,Length[QT]]],{i,Length[ListCharges]}],{r,Length[QT]}];
If[Det[KTab]==0,0,
         If[Min[Pick[Etavec,JKFrozenMask] . Inverse[KTab]]>=0,
Sign[Det[KTab]],0]]
];

FindStableDomains[Inter_,ListHyper_,Nvec_,Etavec_]:=Module[{ListSubsets,ListFlags,ListDistinctFlags,ListStableFlags,ListCharges,QT,KTab},
ListCharges=TrimChargeTable[ListHyper];
(* produce the list of unordered r-tuplets *)ListSubsets=Subsets[ListHyper,{Plus@@Nvec-Length[JKFrozenCartan]}];
     ListStableFlags=
     Select[Flatten[Table[
        If[Det[TrimChargeTable[ListSubsets[[k]]]]==0,{},
      (* construct all ordered r-tuplet *)
        ListFlags=Permutations[ListSubsets[[k]]];
Select[Table[
QT=TrimChargeTable[ListFlags[[j]]];
KTab=Table[Sum[If[MatrixRank[Flatten[{Take[QT,r],{ListCharges[[i]]}},1]]==r,(* charge belongs to r-th graded component *) ListCharges[[i]],ConstantArray[0,Length[QT]]],{i,Length[ListCharges]}],{r,Length[QT]}];
If[Det[KTab]!=0,
{Inter, QT, KTab , (*ListFlags[[j]],*) FlagToHyperplanes[ListFlags[[j]]],Sign[Det[KTab]],Reduce[And@@Map[#>0&,Pick[Etavec,JKFrozenMask] . Inverse[KTab]]]},{}],
{j,Length[ListFlags]}], Length[#]>0&]],
{k,Length[ListSubsets]}],1], Length[#]>0&];
(*ListDistinctFlags=DeleteDuplicates[ListStableFlags,SameFlagQ[#1[[3]],#2[[3]]]&]; *)
ListDistinctFlags=ListStableFlags;
ListDistinctFlags
];

FindDegrees[ListSings_,NumSing_]:=Module[{NumHyperplanes,ListVanishingHyperplanes},
If[Length[NumSing]>0&&Length[ListSings]>0,NumHyperplanes=TrimChargeTable[NumSing] . JKListu+z Table[NumSing[[i,-2]]/2,{i,Length[NumSing]}];
Table[
ListVanishingHyperplanes=Flatten[Position[NumHyperplanes/.Table[JKListu[[j]]->ListSings[[i,1,j]],{j,Length[JKListu]}],0]];
{ListSings[[i,1]],Plus@@Flatten[{Last/@ListSings[[i,2]],-(Last[NumSing[[#]]]&)/@ListVanishingHyperplanes}]},{i,Length[ListSings]}],{}]
];

FindMultiDegree[ListSings_,NumSing_,Inter_,StableFlag_]:=Module[{DenomSing,QT,repu,reput,DenomHyperplanes,NumHyperplanes,ListVanishingHyperplanesDenom,ListVanishingHyperplanesNum,SingIndex},
SingIndex=Position[Map[First,ListSings],Inter][[1,1]];
DenomSing=ListSings[[SingIndex,2]];
DenomHyperplanes=TrimChargeTable[DenomSing] . JKListu+z Table[DenomSing[[i,-2]]/2,{i,Length[DenomSing]}];
NumHyperplanes=TrimChargeTable[NumSing] . JKListu+z Table[NumSing[[i,-2]]/2,{i,Length[NumSing]}];
QT=TrimChargeTable[StableFlag];repu=Table[JKListu[[i]]->(Inverse[QT] . JKListut+Inter)[[i]],{i,Length[JKListu]}];
Table[
ListVanishingHyperplanesDenom=Flatten[Position[Expand[DenomHyperplanes/.repu/.Table[JKListut[[j]]->0,{j,1,i}]],0]]; 
ListVanishingHyperplanesNum=Flatten[Position[Expand[NumHyperplanes/.repu/.Table[JKListut[[j]]->0,{j,1,i}]],0]]; 
Plus@@Flatten[{((Last[DenomSing[[#]]]&)/@ListVanishingHyperplanesDenom),-((Last[NumSing[[#]]]&)/@ListVanishingHyperplanesNum)}],{i,Length[JKListut]}]
];

DisplayFlagListDegrees[ListSings_,NumSing_,ListFlags_]:=Module[{},
If[Length[NumSing]>0&&Length[ListSings]>0,Print["- List of (intersection point, stable flag, sign, multidegree)"];
Print[Table[{
ListFlags[[i,1]],
FlagToHyperplanes[ListFlags[[i,2]]],
Sign[Det[ListFlags[[i,4]]]],FindMultiDegree[ListSings,NumSing,ListFlags[[i,1]],ListFlags[[i,2]]]},{i,Length[ListFlags]}]//MatrixForm]]];

DisplayFlagList[ListFlags_]:=Module[{},
Print["- List of (intersection point, stable flag, sign)"];
Print[Table[{
ListFlags[[i,1]],
FlagToHyperplanes[ListFlags[[i,2]]],
Sign[Det[ListFlags[[i,4]]]]
},{i,Length[ListFlags]}]//MatrixForm]];

DisplaySingList[ListSings_]:=Module[{},
Print["- List of (intersection point, hyperplanes meeting at that point, projective test):"];
Print[Table[{
ListSings[[i,1]],
FlagToHyperplanes[ListSings[[i,2]]],
TestProjectiveIntersection[ListSings,ListSings[[i,1]]] 
},{i,Length[ListSings]}]//MatrixForm]];

DisplayFlagTree[Fl_]:=Module[{LiArrows},
LiArrows=Table[{(Position[Drop[Fl[[2,i]],-2],1][[1,1]]),Position[Drop[Fl[[2,i]],-2],-1][[1,1]],1/2Take[Fl[[2,i]],-2][[1]]},{i,Length[Fl[[2]]]}]/.th[i_]:>i;
Graph[Table[LiArrows[[i,2]]->LiArrows[[i,1]],{i,Length[LiArrows]}],VertexCoordinates->JKVertexCoordinates,VertexLabels->JKVertexLabels,EdgeLabelStyle->Directive[Red,Italic,20],EdgeLabels->Table[(LiArrows[[i,2]]->LiArrows[[i,1]])->LiArrows[[i,3]],{i,Length[LiArrows]}]]];

FlavoredRMatrix[Mat_]:=Module[{RMat=0,l=0},RMat=0Mat;Do[If[Mat[[i,j]]!=0,
RMat[[i,j]]=Table[th[l+k],{k,Abs[Mat[[i,j]]]}];
RMat[[j,i]]=Table[th[l+k],{k,Abs[Mat[[i,j]]]}];
l+=Abs[Mat[[i,j]]];],{i,Length[Mat]},{j,i+1,Length[Mat]}];RMat];

JKIndex[ChargeMatrix_,Nvec_,Etavec_]:=Module[{ListSings,ListStableFlags,Integrand,IndElliptic,ChargeNumMatrix,ListDegrees,j},
If[Length[Etavec]!=Plus@@Nvec,Print["The length of the dimension and stability vectors do not match !"];
];
If[(Length[Transpose[ChargeMatrix]]!=(Plus@@Nvec)+2)&&Length[ChargeMatrix]>0,Print["The width of the charge matrix should equal the rank plus 2 !"];
];
If[Min[Last[Transpose[ChargeMatrix]]]<1,Print["The last column of the charge matrix should be strictly positive integers !"];
];
If[Min[Nvec]<0,Print["The dimension vector should be a vector of positive integers !"];
];
ChargeNumMatrix=Table[MapAt[#-2&,ChargeMatrix[[i]],Length[Etavec]+1],{i,Length[ChargeMatrix]}];
If[$QuiverNoVM,
  ListSings=FindSingularities[ChargeMatrix],
  ListSings=FindSingularities[CompleteChargeMatrix[ChargeMatrix,Nvec]]
  ];
  JKListAllSings=ListSings;
If[$QuiverVerbose,DisplaySingList[ListSings]];
 ListDegrees=FindDegrees[ListSings,CompleteChargeNumMatrix[ChargeNumMatrix,Nvec]]; 
ListStableFlags=Flatten[Table[FindStableFlags[ListSings[[i,1]],ListSings[[i,2]],Nvec,Etavec]
,{i,Length[ListSings]}],1];
Print[Length[ListStableFlags], " stable flags in total"];
JKListAllStableFlags=ListStableFlags;
(* DisplayFlagList[ListStableFlags]; *)
If[$QuiverVerbose,
  DisplayFlagListDegrees[ListSings,CompleteChargeNumMatrix[ChargeNumMatrix,Nvec],ListStableFlags]
  ]; 
Integrand=ZEuler[ChargeMatrix,Nvec];
PrintTemporary["Evaluating JK residue at flag ",Dynamic[j]];
JKEuler=Table[
FullSimplify[JKResidueTrig[ListStableFlags[[j]],Integrand]],{j,Length[ListStableFlags]}];
If[$QuiverVerbose,Print["Euler = ",JKEuler," = ",Plus@@Flatten[JKEuler]]];
JKRelevantStableFlags=Select[Table[If[JKEuler[[i]]=!=0,ListStableFlags[[i]],{}],{i,Length[ListStableFlags]}],Length[#]>0&];
Print["From computing the Euler number, ",Length[JKRelevantStableFlags],
 " stable flags appear to contribute"];
If[$QuiverVerbose,DisplayFlagList[JKRelevantStableFlags]];
If[$QuiverTrig==True,
  If[$QuiverMaxPower==0,Integrand=ZTrig[ChargeMatrix,Nvec]
     ,Integrand=Normal[qSeries[ExpandTheta[ZElliptic[ChargeMatrix,Nvec]]]]];
  PrintTemporary["Evaluating JK residue at flag ",Dynamic[j]];
  JKChiGenus=Table[
  JKResidueTrig[JKRelevantStableFlags[[j]],Integrand],{j,Length[JKRelevantStableFlags]}]
  ,If[$QuiverTrig==False,
  Integrand=ZRational[ChargeMatrix,Nvec];
  PrintTemporary["Evaluating JK residue at flag ",Dynamic[j]];
  JKChiGenus=Table[
  JKResidueRational[JKRelevantStableFlags[[j]],Integrand],{j,Length[JKRelevantStableFlags]}];
  ],JKChiGenus=Select[JKEuler,#=!=0&];];
If[$QuiverVerbose,Print["Chi-genus = ",JKChiGenus," =",FullSimplify[Plus@@Flatten[JKChiGenus]]]];
JKChiGenus
];

JKIndexSplit[ChargeMatrix_,Nvec_,Etavec_,SplitNodes_]:=Module[{ListSings,ListStableFlags,JKListAllIntersections,IndElliptic,ChargeNumMatrix,ListDegrees,Integrand,j,SplitMask},
If[Length[Etavec]!=Plus@@Nvec,Print["The length of the dimension and stability vectors do not match !"];
];
If[(Length[Transpose[ChargeMatrix]]!=(Plus@@Nvec)+2)&&Length[ChargeMatrix]>0,Print["The width of the charge matrix should equal the rank plus 2 !"];
];
If[Min[Last[Transpose[ChargeMatrix]]]<1,Print["The last column of the charge matrix should be strictly positive integers !"];
];
If[Min[Nvec]<0,Print["The dimension vector should be a vector of positive integers !"];
];
ChargeNumMatrix=Table[MapAt[#-2&,ChargeMatrix[[i]],Length[Etavec]+1],{i,Length[ChargeMatrix]}];
SplitMask=Table[If[Length[Position[SplitNodes,i]]>0,1,0],{i,Length[Nvec]}];
(* list of one representative per cycle shape, per node *) 
JKListAllPerms=ListPermutationsWithMultiplicity[SplitMask Nvec];
Print[Length[JKListAllPerms]," partitions with coefficient in table below:"];
Print[MatrixForm[Table[{Map[PermutationToPartition,JKListAllPerms[[k,1]]],JKListAllPerms[[k,2]]},{k,Length[JKListAllPerms]}]]];
JKListAllSings={};
JKListAllStableFlags={};
Do[
If[$QuiverNoVM,
  ListSings=FindSingularities[ChargeMatrix],
  ListSings=FindSingularities[PartialChargeMatrix[ChargeMatrix,Nvec,JKListAllPerms[[k,1]]]]];
ListStableFlags=Flatten[Table[FindStableFlags[ListSings[[i,1]],ListSings[[i,2]],Nvec,Etavec]
,{i,Length[ListSings]}],1];
(* return the list of stable flags for given decomposition of Nvec *)
 JKListAllSings=Append[JKListAllSings,ListSings];
 JKListAllStableFlags=Append[JKListAllStableFlags,ListStableFlags];
Print["Partition",Map[PermutationToPartition,JKListAllPerms[[k,1]]],": ", 
 Length[ListSings]," intersections, ",Length[ListStableFlags], " stable flags in total"];
,{k,Length[JKListAllPerms]}
];
JKListAllIntersections=DeleteDuplicates[Map[First,Flatten[JKListAllSings,1]]];
Print[Length[JKListAllIntersections]," distinct intersections in total"];
JKEuler=Table[
  Print["Partition ",Map[PermutationToPartition,JKListAllPerms[[k,1]]]];
 ListDegrees=FindDegrees[JKListAllSings[[k]],ChargeNumMatrix]; 
 If[$QuiverVerbose, DisplaySingList[JKListAllSings[[k]]];
  (*DisplayFlagList[JKListAllStableFlags[[k]]]; *)
   DisplayFlagListDegrees[JKListAllSings[[k]],ChargeNumMatrix,JKListAllStableFlags[[k]]]
   ]; 
Integrand=ZEulerPartial[ChargeMatrix,Nvec,JKListAllPerms[[k,1]]];
PrintTemporary["Evaluating JK residue at flag (",k,",",Dynamic[j],")"];
JKListAllPerms[[k,2]]Table[
JKResidueTrig[JKListAllStableFlags[[k,j]],Integrand],{j,Length[JKListAllStableFlags[[k]]]}]
  ,{k,Length[JKListAllPerms]}];
If[$QuiverVerbose,Print["Euler = ",JKEuler," = ",Plus@@Flatten[JKEuler]]];
(* identify singularities with non-zero contributions to Euler characteristics *)
JKRelevantStableFlags=Table[Select[Table[If[JKEuler[[k,j]]=!=0,JKListAllStableFlags[[k,j]],{}],{j,Length[JKListAllStableFlags[[k]]]}],Length[#]>0&],{k,Length[JKListAllPerms]}];
Print["From computing the Euler number, ", Map[Length,JKRelevantStableFlags]," stable flags appear to contribute: "];
JKChiGenus=Table[
  Print["Partition ",Map[PermutationToPartition,JKListAllPerms[[k,1]]]];
 (*  ListDegrees=FindDegrees[JKListAllSings[[k]],ChargeNumMatrix]; *)
  If[$QuiverVerbose,DisplayFlagList[JKRelevantStableFlags[[k]]]];
  If[$QuiverTrig==True,
If[$QuiverMaxPower==0,
Integrand=ZTrigPartial[ChargeMatrix,Nvec,JKListAllPerms[[k,1]]],
 Integrand=Normal[qSeries[ExpandTheta[ZEllipticPartial[ChargeMatrix,Nvec,JKListAllPerms[[k,1]]]]]]];
PrintTemporary["Evaluating JK residue at flag (",k,",",Dynamic[j],")"];
JKListAllPerms[[k,2]]Table[
JKResidueTrig[JKRelevantStableFlags[[k,j]],Integrand],{j,Length[JKRelevantStableFlags[[k]]]}]
,If[$QuiverTrig==False,
Integrand=ZRationalPartial[ChargeMatrix,Nvec,JKListAllPerms[[k,1]]];
PrintTemporary["Evaluating JK residue at flag (",k,",",Dynamic[j],")"];
JKListAllPerms[[k,2]]Table[
JKResidueRational[JKRelevantStableFlags[[k,j]],Integrand],{j,Length[JKRelevantStableFlags[[k]]]}]
],Select[JKEuler[[k]],#=!=0&]] ,{k,Length[JKListAllPerms]}];
If[$QuiverVerbose,Print["Chi-genus = ",JKChiGenus," =",Expand[Plus@@Flatten[JKChiGenus]]]];
JKChiGenus
];

JKStableFlagsFromBlocks[dim_, charges_, eta_, root_] :=
  With[{pairs = {FirstPosition[#, 1][[1]], FirstPosition[#, -1][[1]]} & /@ charges},
  Module[{adj, connectedQ, splits, kappaOf, rec, chains},
   adj = ConstantArray[{}, dim];
   Do[adj[[p[[1]]]] = Union[adj[[p[[1]]]], {p[[2]]}]; adj[[p[[2]]]] = Union[adj[[p[[2]]]], {p[[1]]}], {p, pairs}];
   connectedQ[set_] := Module[{seen = {First[set]}, front = {First[set]}},
     While[front =!= {}, front = Complement[Intersection[Union @@ adj[[front]], set], seen]; seen = Union[seen, front]];
     Length[seen] == Length[set]];
   (* splits of a block into two connected parts, the part containing the smallest atom listed first *)
   splits[block_] := Select[{#, Complement[block, #]} & /@ (Prepend[#, First[block]] & /@ Most[Subsets[Rest[block]]]),
     connectedQ[#[[1]]] && connectedQ[#[[2]]] &];
   kappaOf[partition_] := With[{blockOf = Association[Flatten[Thread[# -> First[#]] & /@ partition]]},
     Total[Join[{ConstantArray[0, dim]}, Pick[charges, (blockOf[#[[1]]] === blockOf[#[[2]]]) & /@ pairs]]]];
   rec[partition_, etaCur_, chain_] :=
    If[Length[partition] == dim, Sow[chain],
     With[{kap = kappaOf[partition]},
      Do[With[{sp = s, rest = DeleteCases[partition, block]},
         With[{nk = Total[kap[[sp[[1]]]]], ne = Total[etaCur[[sp[[1]]]]]},
          If[nk != 0,
           With[{c = ne/nk},
            If[c == 0, Message[JKResidue::SumRegular],
             If[c > 0, rec[Join[rest, sp], etaCur - c kap, Append[chain, Join[rest, sp]]]]]]]]],
       {block, Select[partition, Length[#] > 1 &]}, {s, splits[block]}]]];
   If[! connectedQ[Range[dim]], Return[{}]];
   chains = Reap[rec[{Range[dim]}, eta, {{Range[dim]}}]][[2]];
   chains = If[chains === {}, {}, chains[[1]]];
    (chain |-> With[{merges = Module[{fine, coarse, merged},
     Table[fine = chain[[-k]]; coarse = chain[[-k - 1]];
      merged = Select[fine, ! MemberQ[coarse, #] &];
      If[MemberQ[merged[[2]], root] || (! MemberQ[merged[[1]], root] && Min[merged[[2]]] < Min[merged[[1]]]), merged = Reverse[merged]];
      merged, {k, 1, Length[chain] - 1}]]},
      {merges, Sign[Det[Table[kappaOf[chain[[-k - 1]]], {k, Length[merges]}] . Transpose[Table[Total[UnitVector[dim, #] & /@ m[[2]]], {m, merges}]]]]}]) /@ chains
]];

JKResidueFromBlocks[data_, positions_, flag_, root_, jacobian_: False] :=
  With[{dim = Length[data[[2]]]}, 
  Module[{s, a, beta, z0, repOf, terms, newTerms, add, col, vanish, nonv, inv},
   s = data[[5]];
   If[jacobian,
    beta = Transpose[Transpose[data[[4]]] positions];
    With[{others = DeleteCases[Range[dim], root]},
     a = Join[data[[3]], ConstantArray[0, Length[others]]];
     beta = Join[beta, UnitVector[dim, #] & /@ others];
     s = Join[s, ConstantArray[-1, Length[others]]]];
    z0 = 1,
    a = Expand[data[[3]] + data[[4]] . positions]; beta = data[[4]]; z0 = 0];
   (* the root column: its variable is frozen to z0 *)
   a = Expand[a + beta[[All, root]] z0]; beta[[All, root]] = 0;
   (* all atoms of a block share one variable, stored in the column repOf[atom] *)
   repOf = Range[dim];
   terms = <|s -> data[[1]]|>;
   add[e_, v_] := (newTerms[e] = Lookup[newTerms, Key[e], 0] + v);
   Catch[
    Do[With[{fixed = m[[1]], moving = m[[2]], rf = repOf[[m[[1, 1]]]], rm = repOf[[m[[2, 1]]]]},
      col = beta[[All, rm]];
      If[MemberQ[fixed, root], a = Expand[a + col z0], beta[[All, rf]] = beta[[All, rf]] + col];
      beta[[All, rm]] = 0;
      repOf[[moving]] = rf;
      inv = Flatten[Position[col, Except[0], {1}, Heads -> False]];
      vanish = Select[inv, (Expand[a[[#]]] === 0 && Count[Expand[beta[[#]]], Except[0]] == 0) &];
      nonv = Complement[inv, vanish];
      newTerms = <||>;
      KeyValueMap[
       Function[{e, coef},
        Module[{p = -Total[e[[vanish]]], base, e2, invF},
         If[p >= 1,
          base = coef Times @@ (col[[vanish]]^e[[vanish]]);
          e2 = e; e2[[vanish]] = 0;
          If[p == 1, add[e2, base],
           invF = Select[nonv, e[[#]] != 0 &];
           Do[Module[{e3 = e2}, e3[[invF]] -= j;
             add[e3, base Times @@ (Binomial[e[[invF]], j] col[[invF]]^j)]],
            {j, Flatten[Permutations /@ (PadRight[#, Length[invF]] & /@ IntegerPartitions[p - 1, Length[invF]]), 1]}]]]]], terms];
      terms = newTerms;
      If[terms === <||>, Throw[0]]],
     {m, flag}];
    (* everything is merged into the root block: all forms are now the constants a *)
    Total[KeyValueMap[Function[{e, coef},
       With[{nz = Flatten[Position[e, Except[0], {1}, Heads -> False]]}, coef Times @@ (a[[nz]]^e[[nz]])]], terms]]
   ]
]];

JKEllipticResidueFromBlocks[data_, positions_, flag_, root_] :=
  With[{dim = Length[data[[2]]],
  a = Expand[data[[3]] + data[[4]] . positions]},
  Module[{repOf, beta, terms, newTerms, add, col, vanish, nonv, inv, entries},
   beta = data[[4]];
  (* the root column: its variable is frozen to z0 *)
   beta[[All, root]] = 0;
   repOf = Range[dim];
   terms = <|{data[[5]]} -> data[[1]]|>;
   (* exponent matrices are stored without trailing zero rows, so that equal terms share one key *)
   add[e_, v_] := Module[{ee = e},
     While[Length[ee] > 1 && FreeQ[Last[ee], Except[0], {1}, Heads -> False], ee = Most[ee]];
     newTerms[ee] = Lookup[newTerms, Key[ee], 0] + v];
   (* the nonzero entries {k, f, n} of the exponent matrix e restricted to the forms fs *)
   entries[e_, fs_] := Flatten[Table[If[e[[k + 1, f]] =!= 0, {{k, f, e[[k + 1, f]]}}, {}], {k, 0, Length[e] - 1}, {f, fs}], 2];
   Catch[
    Do[With[{fixed = m[[1]], moving = m[[2]], rf = repOf[[m[[1, 1]]]], rm = repOf[[m[[2, 1]]]]},
      col = beta[[All, rm]];
      If[! MemberQ[fixed, root], beta[[All, rf]] = beta[[All, rf]] + col];
      beta[[All, rm]] = 0;
      repOf[[moving]] = rf;
      inv = Flatten[Position[col, Except[0], {1}, Heads -> False]];
      vanish = Select[inv, (Expand[a[[#]]] === 0 && Count[Expand[beta[[#]]], Except[0]] == 0) &];
      nonv = Complement[inv, vanish];
      newTerms = <||>;
      KeyValueMap[
       Function[{e, coef},
        Module[{p = -Total[e[[1 ;; ;; 2, vanish]], 2], van = entries[e, vanish], base, e2},
         If[p >= 1,
          base = coef Times @@ (If[EvenQ[#[[1]]], (ThetaDerivativeAtZero[#[[1]] + 1] z col[[#[[2]]]])^#[[3]],
               ThetaDerivativeAtZero[#[[1]]]^#[[3]]] & /@ van);
          e2 = e; e2[[All, vanish]] = 0;
          If[p == 1, add[e2, base],
           Module[{xx, poly},
            poly = Expand[SeriesCoefficient[
               (Times @@ (With[{k = #[[1]], f = #[[2]], n = #[[3]]},
                   If[EvenQ[k],
                    (Sum[ThetaDerivativeAtZero[k + mm] (z col[[f]])^(mm - 1) xx^(mm - 1)/mm!, {mm, 1, p}]/ThetaDerivativeAtZero[k + 1])^n,
                    (Sum[ThetaDerivativeAtZero[k + mm] (z col[[f]] xx)^mm/mm!, {mm, 0, p - 1}]/ThetaDerivativeAtZero[k])^n]] & /@ van))
               (Times @@ (With[{k = #[[1]], f = #[[2]], n = #[[3]]},
                   Sum[JKThetaD[k + mm, f] (z col[[f]] xx)^mm/mm!, {mm, 0, p - 1}]^n] & /@ entries[e, nonv])),
               {xx, 0, p - 1}]];
            e2[[All, nonv]] = 0;
            Do[If[mon =!= 0,
              Module[{e3 = e2},
               Do[With[{k = v[[1]], f = v[[2]]},
                  If[k >= Length[e3], e3 = PadRight[e3, {k + 1, Length[data[[5]]]}]];
                  e3[[k + 1, f]] += Together[v D[mon, v]/mon]],
                 {v, Union[Cases[{mon}, _JKThetaD, Infinity]]}];
               add[e3, base (mon /. _JKThetaD -> 1)]]],
             {mon, If[Head[poly] === Plus, List @@ poly, {poly}]}]]]]]], terms];
      terms = newTerms;
      If[terms === <||>, Throw[0]]],
     {m, flag}];
    (* everything is merged into the root block: all forms are now the constants a *)
    Total[KeyValueMap[Function[{e, coef},
       coef Times @@ ((If[#[[1]] == 0, Theta[z a[[#[[2]]]]], Derivative[#[[1]]][Theta][z a[[#[[2]]]]]])^#[[3]] & /@ entries[e, Range[Length[data[[5]]]]])],
      terms]]
   ]
]];

JKGenericResidueFromBlocks[integrand_, variables_, positions_, flag_] :=
  With[{xs = Array[JKx, Length[flag]]},
  {shift = Table[Total[Table[If[MemberQ[flag[[j, 2]], i], xs[[j]], 0], {j, Length[flag]}]], {i, Length[positions]}]},
  Module[{expr},
   expr = integrand /. Thread[variables -> positions + shift];
   Do[expr = ResidueFast[expr, {xs[[j]], 0}], {j, Length[flag]}];
   expr
]];

JKResidueAtSingularity[crystal_, hMat_, potential_, etas_,
   mode_ : "Euler", hrule_: {h1-> Subscript[t,1], h2 -> Subscript[t,2], h3 -> y}] :=
  With[{atomTypeList = First /@ crystal[[1]], positions = Last /@ crystal[[1]], root = crystal[[2]]},
   {nvec = Lookup[Counts[atomTypeList], Range[Length[hMat]], 0]},
   {eta = EtaVectorFromEtas[atomTypeList, etas, nvec],
    charges = With[{data = JKLinearIntegrandData[hMat, potential, nvec, "Euler"]},
      With[{val = Expand[data[[3]] + data[[4]] . (Last /@ crystal[[1]])]},
       Union[data[[4]][[Select[Range[Length[val]], data[[5, #]] == -1 && val[[#]] === 0 &]]]]]]},
   With[{stableFlags = JKStableFlagsFromBlocks[Length[atomTypeList], charges, eta, root]},
    If[stableFlags === {}, 0,
      Switch[mode,
        "Euler",
         Total[(#[[2]] JKResidueFromBlocks[JKLinearIntegrandData[hMat, potential, nvec, "Euler"], positions, #[[1]], root, False]) & /@ stableFlags],
        "ChiY",
         Total[(#[[2]] JKResidueFromBlocks[JKLinearIntegrandData[hMat, potential, nvec, "ChiY"], LinearToMultiplicativeWeight[positions,hrule]^2, #[[1]], root, True]) & /@ stableFlags],
        "Elliptic",
         Total[(#[[2]] JKEllipticResidueFromBlocks[JKLinearIntegrandData[hMat, potential, nvec, "Elliptic"], positions, #[[1]], root]) & /@ stableFlags],
        _, Message[JKResidue::UnknownMode]
        ]
      ]]
];

JKInvariantsFromNode[hMat_, potential_, eta_, order_, node_, mode_ : "Euler", prohibitedNodes_ : {}, hrule_ : {h1-> Subscript[t,1], h2 -> Subscript[t,2], h3 -> y}] :=
  With[{theta = If[ListQ[eta], eta, eta[nv]], hs = Symbol["h" <> ToString[#]] & /@ Range[3],
  root = Prepend[ConstantArray[0, 4], node]}, 
  {encodedHMat = Map[h |-> 
  With[{e = Expand[h]}, 
   Append[Coefficient[e, #] & /@ hs, e /. Thread[hs -> 0]]], 
 Map[DeleteDuplicates, hMat, {2}], {3}],
    pert = Partition[RandomSample[Range[10^4], Length[hMat] order], order]/10^6},
   {thetaOf = Function[nv, (val |-> Table[val, order]) /@ theta + pert]},
      {moves = Table[Join[
        Flatten[Table[If[MemberQ[prohibitedNodes, tt], {}, {tt, -#} & /@ encodedHMat[[nn, tt]]], {tt, Length[encodedHMat]}], 1],
        Flatten[Table[If[MemberQ[prohibitedNodes, tt], {}, {tt, #} & /@ encodedHMat[[tt, nn]]], {tt, Length[encodedHMat]}], 1]],
       {nn, Length[encodedHMat]}]},
    (* atoms are expressed as {node, a1, a2, a3, a0} of height a1 h1 + a2 h2 + a3 h3 + a0 *)
    Module[{grow, crystals},
    PrintTemporary["Starting to investigate all crystals starting by type ", node];
     grow[mvs_] := Module[{level = {{root}}, found = {}}, Do[
      level = DeleteDuplicates[Join @@ ((crys |-> Flatten[Table[
        With[{new = Prepend[atom[[2 ;;]] + mv[[2]], mv[[1]]]},
         If[new[[1]] == node && Order[new, root] === 1,
          Nothing, Sort[Append[crys, new]]]],
        {atom, crys}, {mv, mvs[[atom[[1]]]]}], 1]) /@ level)];
        found = Join[found, level], {order - 1}]; found];
     crystals = grow[moves];
     (* translated copies (invariants.tex, sec:coincident): for unframed quivers, the configurations grown with the vector moves
        u -> u +- d in addition to the arrows, but not along the arrows alone, are added at the non-primitive dimension vectors *)
     If[! MemberQ[prohibitedNodes, node], crystals = Join[crystals, Select[Complement[grow[MapThread[Join, {moves,
        With[{e = Expand[JKPotentialDegree[hMat, potential]]}, With[{dd = Append[Coefficient[e, #] & /@ hs, e /. Thread[hs -> 0]]},
         Table[{{nn, dd}, {nn, -dd}}, {nn, Length[hMat]}]]]}]], crystals], GCD @@ Values[Counts[First /@ #]] > 1 &]]];
     (* a crystal is passed on as {atoms, root}: the atoms {node, height} and the position of the root atom *)
     crystals = (crys |-> {{{#[[1]], #[[2 ;; 4]] . hs + #[[5]]} & /@ crys, First[FirstPosition[crys, root, {1}, {1}, Heads -> False]]},
          1/(Times @@ (Factorial /@ Values[Counts[crys]]))}) /@ crystals;
    PrintTemporary["Now computing the JK contribution of the ", Length[crystals], " possible crystals"];
    (* contributions are summed per dimension vector directly, instead of extracting coefficients from the full sum *)
    Merge[(cw |-> With[{nv = Lookup[Counts[First /@ cw[[1, 1]]], Range[Length[hMat]], 0]}, <|nv ->
          (* labelling average for vanishing theta *)
          (cw[[2]] Mean[Map[permutationPerNode |-> JKResidueAtSingularity[cw[[1]], hMat, potential,
               MapThread[{etasOfNode, permutation} |-> Join[etasOfNode[[permutation]], Drop[etasOfNode, Length[permutation]]], {thetaOf[nv], permutationPerNode}],
               mode, hrule],
            If[AnyTrue[Rest[Most[Tuples[Range[0, #] & /@ nv]]], subVector |-> Total[nv] theta . subVector == Total[subVector] theta . nv],
              Tuples[Permutations[Range[#]] & /@ nv], {Range /@ nv}]]]
           )|>]) /@ crystals, Total]
]];

JKResidueFromNode[hMat_, potential_, eta_, order_, node_, mode_ : "Euler", simplify_: True, prohibitedNodes_ : {}, hrule_ : {h1-> Subscript[t,1], h2 -> Subscript[t,2], h3 -> y}] :=
  1 + SeriesFromInvariants[JKInvariantsFromNode[hMat, potential, eta, order, node, mode, prohibitedNodes, hrule], simplify];

JKResidueFromCrystals[hMat_, potential_, eta_, order_, mode_ : "Euler", simplify_: True, hrule_ : {h1-> Subscript[t,1], h2 -> Subscript[t,2], h3 -> y}] :=
  1 + SeriesFromInvariants[Merge[Array[
    JKInvariantsFromNode[hMat, potential, eta, order, #, mode,
      Range[# - 1], hrule] &, Length[hMat]], Total], simplify];

FramedJKResidue[hMat_, potential_, eta_, order_, framingArrows_, mode_ : "Euler", simplify_: True, hrule_ : {h1-> Subscript[t,1], h2 -> Subscript[t,2], h3 -> y}] := 
  With[{fpotential=Replace[potential, Phi[abc_, abd_, abe_] -> Phi[abc + 1, abd + 1, abe], 
           All],
        (* the framing node (dimension 1) gets -eta.n for the dimension vector n of the unframed nodes, so that the
           stability of the framed representation is (-eta.n, eta) (King stability with zero total) *)
        feta = Function[nv, Join[{-eta . Rest[nv]}, eta]],
        fMat = FramedHeightMatrix[hMat, framingArrows]},
    1 + SeriesFromInvariants[
      Association[(First[#][[2 ;;]] -> Last[#]) & /@ Normal[
        JKInvariantsFromNode[fMat, fpotential, feta, order+1, 1, mode, {1}, hrule]
      ]], 
      simplify]
];

D6FramedJKResidue[hMat_, potential_, i_, eta_, Nn_, mode_ : "Euler", simplify_: True, hrule_ : {h1-> Subscript[t,1], h2 -> Subscript[t,2], h3 -> y}] := 
  FramedJKResidue[hMat, potential, eta, Nn, {{0, i, 0}}, mode, simplify, hrule];

D4FramedJKResidue[hMat_, potential_, i_, j_, k_, eta_, Nn_, mode_ : "Euler", simplify_: True, hrule_ : {h1-> Subscript[t,1], h2 -> Subscript[t,2], h3 -> y}] := 
  FramedJKResidue[hMat, potential, eta, Nn, {{0, i, (h3 - hMat[[i, j, k]])/2}, {j, 0, (h3 - hMat[[i, j, k]])/2}}, mode, simplify, hrule];

ChiYFromJKResidue[hMat_, potential_, eta_, order_, weight_:{-100, 101}, simplify_: True]:= With[{w=If[weight[[0]]===List, weight, {D[weight, h1]+D[weight, Subscript[t,1]],D[weight, h2]+D[weight, Subscript[t,2]]}]},
1 + SeriesFromInvariants[
  (inv |-> Limit[inv/.{Subscript[t,1]->Subscript[t,1] z^w[[1]], Subscript[t,2]->Subscript[t,2] z^w[[2]]},z->0]) /@ 
  Merge[Array[
    JKInvariantsFromNode[hMat, potential, eta, order, #, "ChiY",
      Range[# - 1]] &, Length[hMat]], Total], simplify]];

(* ::Section:: *)
(*Flow tree formula*)


FlowTreeFormula[Mat_,Cvec_,Nvec_]:=If[Plus@@Nvec==0,0,OmAttbToOmAtt[DivisorSum[GCD@@Nvec,
MoebiusMu[#]/# (y-1/y)/(y^#-y^(-#)) FlowTreeFormulaRat[Mat,Cvec,Nvec/#,y^#]&]]];

FlowTreeFormulaRat[Mat_,Cvec_,Nvec_,y_]:=Module[{QPoinca,Cvec0},
  If[Length[Union[{Length[Cvec],Length[Mat],Length[Nvec]}]]>1,      
 Print["FlowTreeFormula: Length of DSZ matrices, FI and dimension vectors do not match !"]];
  If[Max[Abs[Flatten[Mat+Transpose[Mat]]]]>$QuiverPrecision,
Print["FlowTreeFormulaRat: DSZ matrix is not antisymmetric !"]];
  If[Max[Nvec]<0,Print["FlowTreeFormulaRat: The dimension vector must be positive !"]];
  If[Plus@@Nvec==0,Return[0]];
  If[Plus@@Nvec==1,Return[OmAttb[Nvec,y]]];
Cvec0=Cvec-(Plus@@(Nvec Cvec))/(Plus@@Nvec);
  If[(Abs[Plus@@(Nvec Cvec)]>$QuiverPrecision)&&$QuiverVerbose,      
Print["FlowTreeFormula: FI terms do not sum up to zero, shifting",Cvec," to ",Cvec0]] ;
  If[$QuiverVerbose,PrintTemporary["FlowTreeFormulaRat: Evaluating tree indices..."]];
  QPoinca=EvalTreeIndex[Mat,Cvec0,TreePoincarePolynomialRat[Nvec,y]]
];

TreePoincarePolynomialRat[gam_,y_]:=Module[{JKListAllPart},
	JKListAllPart=ListAllPartitions[gam];
    Sum[Treeg[JKListAllPart[[i]],y]SymmetryFactor[JKListAllPart[[i]]]
		Product[OmAttb[JKListAllPart[[i,j]],y],{j,Length[JKListAllPart[[i]]]}],{i,Length[JKListAllPart]}]];

TropicalVertex[m_,{n1_,n2_},LiOm1_,LiOm2_]:=Module[{$QuiverOmSbasis=0,w},
(* LiOm1 is a finite list of nonvanishing OmAtt[{p,0},y], LiOm2 is a finite list of nonvanishing OmAtt[{0,p},y] *)
FlowTreeFormula[{{0,m},{-m,0}},{1/n1,-1/n2},{n1,n2}]
/. OmAtt[{p_,0},w_]:>(LiOm1[[p]]/.y->w)/;p<=Length[LiOm1]
/. OmAtt[{0,p_},w_]:>(LiOm2[[p]]/.y->w)/;p<=Length[LiOm2]
/.OmAtt[x___]:>0];

EvalTreeIndex[Mat_,Cvec_,f_]:=If[$QuiverFlowTreeOpt==3,
f/.{Treeg[Li_,y_]:>
  TreeIndexOpt[
	Table[Sum[Li[[i,k]]Li[[j,l]]Mat[[k,l]],{k,Length[Mat]},{l,Length[Mat]}],
      {i,Length[Li]},{j,Length[Li]}],
	Table[Sum[Li[[i,k]] Cvec[[k]],{k,Length[Mat]}],{i,Length[Li]}],y]},
	f/.{Treeg[Li_,y_]:>TreeIndex[
	Table[Sum[Li[[i,k]]Li[[j,l]]Mat[[k,l]],{k,Length[Mat]},{l,Length[Mat]}],
      {i,Length[Li]},{j,Length[Li]}],
	Table[Sum[Li[[i,k]] Cvec[[k]],{k,Length[Mat]}],{i,Length[Li]}],y]}];
	
TreeIndexOpt[Mat_,Cvec_,y_]:=Module[{m,RCvec},
m=Length[Cvec];
If[m==1,1,
RCvec=1/1000/$QuiverPerturb2 Table[Random[Integer,{1,1000}],{i,m}];
	RCvec[[m]]=-Sum[RCvec[[i]],{i,m-1}];
If[$QuiverVerbose&&m>5,PrintTemporary["TreeIndexOpt: evaluating for ",m," centers"]];
TreeIndexRecursive[Mat,Cvec+RCvec,ConstantArray[1,m],y]]];

TreeIndexRecursive[Mat_,Cvec_,Nvec_,y_]:=Module[{Li,gLR,gLRMult,Cvec2},
If [Plus@@Nvec==1,1,
(*Print["TreeIndexRecursive: evaluating for ",Nvec]; *)
(* list of subvectors, except 0 and Nvec *)
Li=Drop[Drop[SubVectors[Nvec],1],-1];
Sum[gLR=Sum[Mat[[i,j]] gL[[i]] (Nvec[[j]]-gL[[j]]),{i,Length[Nvec]},{j,Length[Nvec]}];
(*##*)
If[gLR<=0|| Sum[Cvec[[i]]gL[[i]],{i,Length[Cvec]}]<=0,0,
 gLRMult=Sum[QuiverMultiplierMat[i,j]Mat[[i,j]] gL[[i]] (Nvec[[j]]-gL[[j]]),{i,Length[Nvec]},{j,Length[Nvec]}];
 Cvec2=Cvec+Table[Sum[Nvec[[j]]Mat[[j,i]],{j,Length[Nvec]}],{i,Length[Nvec]}]Sum[gL[[i]]Cvec[[i]],{i,Length[Nvec]}]/gLR;
(-1)^(gLRMult+1)(y^gLRMult-y^(-gLRMult))/(y-1/y)TreeIndexRecursive[Mat,Cvec2,gL,y]TreeIndexRecursive[Mat,Cvec2,Nvec-gL,y]
],{gL,Li}]]];	

TreeIndex[Mat_,Cvec_,y_]:=Module[{m,ListPerm,i,j,k,RCvec},
	m=Length[Cvec];
	If[m==1,1,
	 If[$QuiverVerbose,
        If[Abs[Plus@@Cvec]>$QuiverPrecision,Print["TreeIndex: Cvec does not sum to zero !"]];
	];
	ListPerm=Permutations[Range[m]];
If[$QuiverVerbose,
        Do[ If[Abs[Sum[Cvec[[ListPerm[[j,i]]]],{i,k}]]<=$QuiverPrecision, 
           If[Abs[Sum[Mat[[ListPerm[[j,i1]],ListPerm[[j,i2]]]],
                {i1,k},{i2,k+1,m}]]>$QuiverPrecision,
               Print["CoulombIndex: FI sit on wall of marginal stability"];Break[]];
          ],{k,1,IntegerPart[m/2]},{j,Length[ListPerm]}
       ]];
	RCvec=1/1000/$QuiverPerturb2 Table[Random[Integer,{1,1000}],{i,m}];
	RCvec[[m]]=-Sum[RCvec[[i]],{i,m-1}];
	If[$QuiverVerbose&&m>5,PrintTemporary["TreeIndex: evaluating for ",m," centers"]];
 Which[$QuiverFlowTreeOpt==0,
        (y-1/y)^(1-m) (-1)^(Sum[QuiverMultiplierMat[i,j] Mat[[i,j]],{i,Length[Cvec]},{j,i+1,m}]+m-1)
        Sum[y^( Sum[QuiverMultiplierMat[ListPerm[[k,i]],ListPerm[[k,j]]] 
        Mat[[ListPerm[[k,i]],ListPerm[[k,j]]]],{i,m},{j,i+1,m}])
		TreeF[Table[Mat[[ListPerm[[k,i]],ListPerm[[k,j]]]],{i,m},{j,m}],
                 Table[Cvec[[ListPerm[[k,i]]]]+RCvec[[ListPerm[[k,i]]]],{i,m}]],
       {k,Length[ListPerm]}],
       $QuiverFlowTreeOpt==1,
       (y-1/y)^(1-m) (-1)^(Sum[QuiverMultiplierMat[i,j] Mat[[i,j]],{i,Length[Cvec]},{j,i+1,m}]+m-1)
Sum[y^( Sum[QuiverMultiplierMat[ListPerm[[k,i]],ListPerm[[k,j]]] Mat[[ListPerm[[k,i]],ListPerm[[k,j]]]],{i,m},{j,i+1,m}])
		TreeFAlt1[Table[Mat[[ListPerm[[k,i]],ListPerm[[k,j]]]],{i,m},{j,m}],
                 Table[Cvec[[ListPerm[[k,i]]]]+RCvec[[ListPerm[[k,i]]]],{i,m}]],
       {k,Length[ListPerm]}],
       $QuiverFlowTreeOpt==2,
       (y-1/y)^(1-m) (-1)^(Sum[QuiverMultiplierMat[i,j] Mat[[i,j]],{i,Length[Cvec]},{j,i+1,m}]+m-1)
Sum[y^( Sum[QuiverMultiplierMat[ListPerm[[k,i]],ListPerm[[k,j]]] Mat[[ListPerm[[k,i]],ListPerm[[k,j]]]],{i,m},{j,i+1,m}])
		TreeFAlt2[Table[Mat[[ListPerm[[k,i]],ListPerm[[k,j]]]],{i,m},{j,m}],
                 Table[Cvec[[ListPerm[[k,i]]]]+RCvec[[ListPerm[[k,i]]]],{i,m}]], 
       {k,Length[ListPerm]}],
       $QuiverFlowTreeOpt==3,
       TreeIndexOpt[Mat,Cvec,y]
       ]]
];
		
TreeF[Mat_,Cvec_]:=Module[{ListPlaneTrees},
  ListPlaneTrees=Groupings[Range[Length[Mat]],2];
  Sum[PlaneTreeSign[Mat,Cvec,ListPlaneTrees[[i]]],{i,Length[ListPlaneTrees]}]
];	

PlaneTreeSign[Mat_,Cvec_,Li_]:=Module[{Li1,Li2,g12,Cvec2},
  (* here Li is a grouping specifying a plane tree *)
  If[Depth[Li]==1,1,
  If[Depth[Li]==2,
    Li1=Flatten[{Li[[1]]}];
    Li2=Flatten[{Li[[2]]}];
    1/2(Sign[DSZProdAbelian[Mat,Li1,Li2]]+Sign[Sum[Cvec[[Li1[[i]]]],{i,Length[Li1]}]]),
  Li1=Flatten[{Li[[1]]}];
  Li2=Flatten[{Li[[2]]}];
g12=DSZProdAbelian[Mat,Li1,Li2];
 If[(g12==0)|| Sign[g12]!=Sign[Sum[Cvec[[Li1[[i]]]],{i,Length[Li1]}]],0,
Cvec2=Cvec+Sum[Cvec[[Li1[[j]]]],{j,Length[Li1]}]/g12
      Table[DSZProdAbelian[Mat,Li1,{i}]+DSZProdAbelian[Mat,Li2,{i}],{i,Length[Mat]}];
 Sign[g12]
   PlaneTreeSign[Mat,Cvec2,Li[[1]]]*PlaneTreeSign[Mat,Cvec2,Li[[2]]]
  ]]]];
	
	
TreeFAlt1[Mat_,Cvec_]:=Module[{Li,n},
  n=Length[Mat];
  Which[n==1,1,
  n==2,1/2(Sign[Cvec[[1]]]+Sign[Mat[[1,2]]]),
  n>2,
  Li=Select[PlaneTreeSplitList[n],(Length[#]<n)&];
  Plus@@Flatten[{1/2^(n-1)Product[Sign[Sum[Cvec[[k]],{k,i}]],{i,n-1}]
  ,Table[-TreeFAlt1[SubDSZAbelian[Mat,Li[[i]]],SubCvecAbelian[Cvec,Li[[i]]]]
  Product[TreeFAlt1Att[Table[Mat[[Li[[i,j,k]],Li[[i,j,l]]]],{k,Length[Li[[i,j]]]},{l,Length[Li[[i,j]]]}]],{j,Length[Li[[i]]]}],
  {i,Length[Li]}]}]
]];

TreeFAlt1Att[Mat_]:=Module[{Li,n},
n=Length[Mat];
Which[n==1,1,
n>=2,1/2^(n-1)Product[Sign[Sum[Mat[[k,j]],{k,n},{j,i}]],{i,n-1}]]];	
	
TreeFAlt2[Mat_,Cvec_]:=Module[{Li,n},
  n=Length[Mat];
  Which[n==1,1,
  n==2,1/2(Sign[Cvec[[1]]]+Sign[Mat[[1,2]]]),
  n>2,
  Li=Select[PlaneTreeSplitList[n],(Length[#]<n-1)&&(Length[Position[Map[Length,#],2]]==0)&];
  Plus@@Flatten[{1/2^(n-1)Product[Sign[Sum[Cvec[[k]],{k,i}]]+Sign[Mat[[i,i+1]]],{i,n-1}]
  ,Table[-TreeFAlt2[SubDSZAbelian[Mat,Li[[i]]],SubCvecAbelian[Cvec,Li[[i]]]]
  Product[TreeFAlt2Att[Table[Mat[[Li[[i,j,k]],Li[[i,j,l]]]],{k,Length[Li[[i,j]]]},{l,Length[Li[[i,j]]]}]],{j,Length[Li[[i]]]}],
  {i,Length[Li]}]}]
]];

TreeFAlt2Att[Mat_]:=Module[{Li,n},
  n=Length[Mat];
  Which[n==1,1,
  n==2,0,
  n>2,1/2^(n-1)Product[Sign[Sum[Mat[[k,j]],{k,n},{j,i}]]+Sign[Mat[[i,i+1]]],{i,n-1}]]];	
	
PlaneTreeSplitList[n_]:=Module[{i,li},If[n==1,{{{1}}},
  li=PlaneTreeSplitList[n-1];
  Flatten[Table[{Append[Drop[li[[i]],-1],Union[Last[li[[i]]],{n}]],Append[li[[i]],{n}]},{i,Length[li]}],1]
]];

DSZProdAbelian[Mat_,Li1_,Li2_]:=Sum[Mat[[Li1[[i]],Li2[[j]]]],{i,Length[Li1]},{j,Length[Li2]}];

SubDSZAbelian[Mat_,Li_]:=Table[Sum[Mat[[Li[[i,k]],Li[[j,l]]]],{k,Length[Li[[i]]]},{l,Length[Li[[j]]]}],{i,Length[Li]},{j,Length[Li]}];

SubCvecAbelian[Cvec_,Li_]:=Table[Sum[Cvec[[Li[[i,k]]]],{k,Length[Li[[i]]]}],{i,Length[Li]}];

SubFIAbelian[Cvec_,Li_]:=Table[Sum[Cvec[[Li[[i,k]]]],{k,Length[Li[[i]]]}],{i,Length[Li]}];

ListFirstWalls[Mat_,Cvec_,Nvec_]:=Module[{Li,LiDSZ,LiDSZNonZero,LiCvec,LiSimul,LiBatch,PrimBasis},
Li=BinarySplits[Nvec];
(* table of DSZ products <g_L,g_R> *)
LiDSZ=Table[Sum[Li[[k,i]](Nvec[[j]]-Li[[k,j]])Mat[[i,j]],{i,Length[Mat]},{j,Length[Mat]}],{k,Length[Li]}];
LiDSZNonZero=Select[Range[Length[LiDSZ]],LiDSZ[[#]]!=0&];
(* table of FI parameters after discrete flow *)
LiCvec=Table[If[LiDSZ[[k]]!=0,Cvec+Table[Sum[Nvec[[j]]Mat[[j,i]],{j,Length[Nvec]}],{i,Length[Nvec]}]Sum[Li[[k,i]]Cvec[[i]],{i,Length[Nvec]}]/LiDSZ[[k]],{}],{k,Length[Li]}];
(* collect g_L by batches such that all reach the wall at the same time *)
LiSimul=Select[Union[Table[If[LiDSZ[[k]]!=0,Select[LiDSZNonZero,Plus@@(LiCvec[[k]] Li[[#]])==0&],{}],{k,Length[Li]}]],Length[#]>0&];
Table[
LiBatch=Table[{ToPrimitive[Li[[LiSimul[[l,k]]]]],ToPrimitive[Nvec-Li[[LiSimul[[l,k]]]]]},{k,Length[LiSimul[[l]]]}];
MaximalBy[LiBatch,#[[1,2]]+#[[2,2]]&][[1]],{l,Length[LiSimul]}]];

NonAbelianFlowTreeFormula[Mat_,Cvec_,Nvec_]:=Module[{Li,LiWalls,gL,gR,gLR,Nvec2,Cvec2,Cvecflip,ListAllPart},
If[(Length[Select[Nvec,#>0&]]<=1)||Plus@@(Nvec(Cvec^2))==0,
(*Print[Nvec,": no flow"];*)
OmAttb[Nvec,y],
PrintTemporary["NonAbelianFlowTreeFormula: ",Nvec];
LiWalls=ListFirstWalls[Mat,Cvec, Nvec];
Plus@@Prepend[Table[
{gL,gR}={LiWalls[[l,1,1]],LiWalls[[l,2,1]]};
Nvec2={LiWalls[[l,1,2]],LiWalls[[l,2,2]]};
Cvec2={gL . Cvec,gR . Cvec};
gLR=Sum[Mat[[i,j]] gL[[i]] (Nvec[[j]]-gL[[j]]),{i,Length[Nvec]},{j,Length[Nvec]}];
Cvecflip=Table[Sum[Nvec[[j]]Mat[[j,i]],{j,Length[Nvec]}],{i,Length[Nvec]}]Sum[gL[[i]]Cvec[[i]],{i,Length[Nvec]}]/gLR;
(*Print[Nvec2,",",gLR,",",Cvecflip]; *)
ListAllPart=Drop[ListAllPartitions[Nvec2],1];
If[gLR Cvec2[[1]]<0,0,
Sum[If[$QuiverFlowTreeMethod,
EvalReinekeIndex[{{0,gLR},{-gLR,0}},Cvec2,Coulombg[ListAllPart[[i]],y]],EvalCoulombIndex[{{0,gLR},{-gLR,0}},{{0,gLR},{-gLR,0}},Cvec2,Coulombg[ListAllPart[[i]],y]]]
SymmetryFactor[ListAllPart[[i]]]
		Product[NonAbelianFlowTreeFormula[Mat,Cvec+Cvecflip/Nvec2[[2]],ListAllPart[[i,j]] . {gL,gR}],{j,Length[ListAllPart[[i]]]}],
{i,Length[ListAllPart]}]]
,{l,Length[LiWalls]}],OmAttb[Nvec,y]]
]];




(* ::Section:: *)
(*Attractor tree formula*)


AttractorTreeFormula[Mat_,Cvec_,Nvec_]:=OmAttbToOmAtt[AttractorTreeFormulaRat[Mat,Cvec,Nvec]];

AttractorTreeFormulaRat[Mat_,Cvec_,Nvec_]:=Module[{RMat,QPoinca,Cvec0},
  If[Length[Union[{Length[Cvec],Length[Mat],Length[Nvec]}]]>1,      Print["AttractorTreeFormulaRat: Length of DSZ matrices, FI and dimension vectors do not match !"]];
  If[Max[Abs[Flatten[Mat+Transpose[Mat]]]]>$QuiverPrecision,
		Print["AttractorTreeFormulaRat: DSZ matrix is not antisymmetric !"]];If[Max[Nvec]<0,Print["AttractorTreeFormulaRat: The dimension vector must be positive !"]];
 If[Max[Nvec]<0,Print["TreeFlowFormula: The dimension vector must be positive !"]];
  If[Plus@@Nvec==0,Return[0]];
  If[Plus@@Nvec==1,Return[1]];
Cvec0=Cvec-(Plus@@(Nvec Cvec))/(Plus@@Nvec);
  If[(Abs[Plus@@(Nvec Cvec)]>$QuiverPrecision)&&$QuiverVerbose,       
		Print["AttractorTreeFormulaRat: FI terms do not sum up to zero, shifting",Cvec," to ",Cvec0]] ;
  If[$QuiverVerbose,PrintTemporary["AttractorTreeFormulaRat: Evaluating tree indices..."]]; 
  QPoinca=EvalAttractorIndex[Mat,Cvec0,TreePoincarePolynomialRat[Nvec,y]] 
];

AttractorIndex[Mat_,Cvec_,y_]:=Module[{m,ListPerm,ListVertices},
m=Length[Mat];
If[$QuiverVerbose&&m>5,PrintTemporary["AttractorIndex: evaluating for ",m," centers"]];
ListPerm=Permutations[Range[m]];
ListVertices=Map[AttractorTreeVertices,AttractorTreeList[m]];
Sum[(-y)^( Sum[QuiverMultiplierMat[ListPerm[[k,i]],ListPerm[[k,j]]] Mat[[ListPerm[[k,i]],ListPerm[[k,j]]]],{i,m},{j,i+1,m}])AttractorF[ListVertices,Mat[[ListPerm[[k]],ListPerm[[k]]]],Cvec[[ListPerm[[k]]]]],{k,Length[ListPerm]}]/(y-1/y)^(m-1)];

EvalAttractorIndex[Mat_,Cvec_,f_]:=f/.{Treeg[Li_,y_]:>
 AttractorIndex[
	Table[Sum[Li[[i,k]]Li[[j,l]]Mat[[k,l]],{k,Length[Mat]},{l,Length[Mat]}],
      {i,Length[Li]},{j,Length[Li]}],
	Table[Sum[Li[[i,k]] Cvec[[k]],{k,Length[Mat]}],{i,Length[Li]}],y]};

AttractorF[ListVertices_,Mat_,Cvec_]:=Module[{Li,RootVertex,i,k},
Sum[
RootVertex=Last[ListVertices[[k]]];
(-1)^(Length[ListVertices[[k]]]-1)(Attractorg[SubDSZAbelian[Mat,RootVertex],SubFIAbelian[Cvec,RootVertex]]-Attractorg[SubDSZAbelian[Mat,RootVertex]]) 
Product[
Attractorg[SubDSZAbelian[Mat,ListVertices[[k,i]]]],{i,Length[ListVertices[[k]]]-1}],{k,Length[ListVertices]}]
];

Attractorg[Mat_,Cvec_]:=
Module[{Gam,m},Gam=Table[Sum[Cvec[[i]],{i,1,k}],{k,Length[Mat]-1}];
m=Count[Gam,0];If[OddQ[m],0,1/(m+1)
Product[If[Gam[[k]]==0,1,Sign[-Gam[[k]]]],{k,Length[Mat]-1}]/2^(Length[Mat]-1)]];
Attractorg[Mat_]:=Attractorg[Mat,ConstantArray[1,Length[Mat]] . Mat];

AttractorTreeList[n_]:=Groupings[Range[n],Drop[Range[n],1]];

(* compute charges attached at each vertex; the last is the root vertex *)
AttractorTreeVertices[t_]:=Module[{Triples,Triple,Li,LiCharges},
Triples=AttractorTreeTriples[t];
LiCharges={};
While[Length[Triples]>0,
Triple=First[Triples];
AppendTo[LiCharges,Drop[Triple,1]];
Triples=Drop[Triples,1]//.{Triple[[1]]:>Flatten[Drop[Triple,1]]};
];
Table[If[IntegerQ[LiCharges[[i,j]]],{LiCharges[[i,j]]},LiCharges[[i,j]]],{i,Length[LiCharges]},{j,Length[LiCharges[[i]]]}]
];

(* generate list of vertices with their descendants - taken from GaltHat *)
AttractorTreeTriples[t_]:=Module[{Li,nM,po,t1},
t1=t;Li={};
While[Length[t1]>0,
nM=Max[t1];
(* look for all lists which do not contain sublists *)
po=Cases[t1,x_List/;VectorQ[x],Infinity];
If[Depth[t1]==2,
AppendTo[Li,Flatten[{nM+1,t1}]];t1={};,
Do[
AppendTo[Li,Flatten[{nM+i,po[[i]]}]];
t1=(t1/.po[[i]]->nM+i);
,{i,Length[po]}]];
];
Li];






(* ::Section:: *)
(*Joyce formula (formerly called Joyce-Song)*)


JoyceSongFormula[Mat_,Cvec1_,Cvec2_,f_]:=JoyceFormula[Mat,Cvec1,Cvec2,f];

JoyceFormula[Mat_,Cvec1_,Cvec2_,f_]:=f/.{
Omb[Nvec_,y_]:>Module[{Li},
Li=ListAllPartitions[Nvec];
Sum[JoyceIndex[Mat,Li[[i]],Cvec1,Cvec2,y]Product[Omb[Li[[i,j]],y],{j,Length[Li[[i]]]}],{i,Length[Li]}]],
HiggsG[Nvec_,y_]:>Module[{Li,Per},
Li=ListAllPartitions[Nvec];
Sum[Per=Permutations[Li[[i]]];
Sum[SFactor[Per[[j]],Cvec1,Cvec2](-1)^(Length[Per[[j]]]-1)/(y-1/y)^(Length[Per[[j]]]-1)Product[HiggsG[Per[[j,k]],y],{k,Length[Per[[j]]]}]
(-y)^(-Sum[DSZProd[Mat,Per[[j,k]],Per[[j,l]]],{k,Length[Per[[j]]]},{l,k+1,Length[Per[[j]]]}]),{j,Length[Per]}],{i,Length[Li]}]]};



SFactor[Li_,Cvec1_,Cvec2_]:=Product[If[Slope[Li[[i]],Cvec1]<=Slope[Li[[i+1]],Cvec1],If[Slope[Sum[Li[[j]],{j,1,i}],Cvec2]>Slope[Sum[Li[[j]],{j,i+1,Length[Li]}],Cvec2],-1,0],If[Slope[Sum[Li[[j]],{j,1,i}],Cvec2]<=Slope[Sum[Li[[j]],{j,i+1,Length[Li]}],Cvec2],1,0]],{i,1,Length[Li]-1}];

UFactor[al_,Cvec1_,Cvec2_]:=Module[{Par1,Par2,Ufactor1,altot,be,ga,Inter},Par1=Flatten[Map[Permutations,IntegerPartitions[Length[al]]],1] ;
altot=Sum[al[[i]],{i,Length[al]}];
Ufactor1=0;
Do[
Inter=PartitionToInvervals[Par1[[p1]]];
be=Table[Sum[al[[i]],{i,Inter[[j]]+1,Inter[[j+1]]}],{j,Length[Par1[[p1]]]}];
If[ (* test if all alphas have same slope *)Union[Flatten[Table[Slope[be[[j]],Cvec1]-Slope[al[[i]],Cvec1],{j,1,Length[Par1[[p1]]]},{i,PartitionToInvervals[Par1[[p1]]][[j]]+1,PartitionToInvervals[Par1[[p1]]][[j+1]]}]]]=={0},
Par2=Flatten[Map[Permutations,IntegerPartitions[Length[Par1[[p1]]]]],1];
Do[
Inter=PartitionToInvervals[Par2[[p2]]];
ga=Table[Sum[be[[i]],{i,Inter[[j]]+1,Inter[[j+1]]}],{j,Length[Par2[[p2]]]}];
(* test if all gammas have same slope *)
If[Union[Flatten[Table[Slope[ga[[j]],Cvec2]-Slope[altot,Cvec2],{j,1,Length[Par2[[p2]]]}]]]=={0},
Ufactor1+=(-1)^(Length[Par2[[p2]]]-1)/Length[Par2[[p2]]] Product[SFactor[Sequence[Table[be[[i]],{i,PartitionToInvervals[Par2[[p2]]][[j]]+1,PartitionToInvervals[Par2[[p2]]][[j+1]]}]],Cvec1,Cvec2],{j,Length[Par2[[p2]]]}]/Product[Par1[[p1,i]]!,{i,Length[Par1[[p1]]]}];
],{p2,1,Length[Par2]}];
],{p1,1,Length[Par1]}];Ufactor1];

LFactor[Mat_,Li_,y_]:=Module[{n,ListPruferCode,ListPairs},
n=Length[Li];
ListPruferCode=If[n>2,Flatten[Outer[List,Sequence@@Table[Range[n],{n-2}]],n-3],{{}}];
ListPairs=Table[EdgeList[CodeToLabeledTreeAlt[ListPruferCode[[k]]]]/.{i_<->j_:>{i,j}},{k,Length[ListPruferCode]}];
Sum[(* sum over trees k *)
Product[(* product over edges i *)
DSZkappa[DSZProd[Mat,Li[[ListPairs[[k,i,1]]]],Li[[ListPairs[[k,i,2]]]]],y]
,{i,Length[ListPairs[[k]]]}],
{k,Length[ListPairs]}]
];

JoyceIndex[Mat_,Li_,Cvec1_,Cvec2_,y_]:=Module[{Per},
Per=Permutations[Li];
If[$QuiverVerbose,PrintTemporary["JoyceIndex: evaluating for ",Length[Li]," centers"]];
Sum[UFactor[Per[[j]],Cvec1,Cvec2]
 (-1)^(Length[Per[[j]]]-1)/(y-1/y)^(Length[Per[[j]]]-1)
 (-y)^(-Sum[ DSZProd[Mat,Per[[j,k]],Per[[j,l]]],{k,Length[Per[[j]]]},
 {l,k+1,Length[Per[[j]]]}]),{j,Length[Per]}]];

JoyceIndexAlt[Mat_,Li_,Cvec1_,Cvec2_,y_]:=Module[{n,Per,ListPruferCode,ListPairs},
n=Length[Li];
ListPruferCode=If[n>2,Flatten[Outer[List,Sequence@@Table[Range[n],{n-2}]],n-3],{{}}];
ListPairs=Table[EdgeList[CodeToLabeledTreeAlt[ListPruferCode[[k]]]]/.{i_<->j_:>{i,j}},{k,Length[ListPruferCode]}];
Per=Permutations[Li];
If[$QuiverVerbose,PrintTemporary["JoyceIndexAlt: evaluating for ",Length[Li]," centers"]];
(-1)^(Sum[DSZProd[Mat,Li[[i]],Li[[j]]],{i,n},{j,i+1,n}])/2^(n-1)
Sum[(* sum over permutations j *)UFactor[Per[[j]],Cvec1,Cvec2]
Sum[(* sum over trees k *)
Product[(* product over edges i *)
DSZkappa[DSZProd[Mat,Per[[j,ListPairs[[k,i,1]]]],Per[[j,ListPairs[[k,i,2]]]]],y]
,{i,Length[ListPairs[[k]]]}],
{k,Length[ListPairs]}]
,{j,Length[Per]}]];

Slope[Nvec_,Cvec_]:=Sum[Nvec[[i]] Cvec[[i]],{i,Length[Nvec]}]/Plus@@Nvec;

(** turn integer partition of length l into intervals a_0<a_1<...<a_l **)
PartitionToInvervals[pa_]:=Table[Sum[pa[[j]],{j,1,i}],{i,0,Length[pa]}];

DSZProd[Mat_,Nvec1_,Nvec2_]:=Sum[QuiverMultiplierMat[i,j] Mat[[i,j]]Nvec1[[i]]Nvec2[[j]],{i,Length[Nvec1]},{j,Length[Nvec2]}];

DSZkappa[m_,y_]:=(y^m-y^(-m))/(y-1/y);

(* Substitute for Combinatorica : *)
CodeToLabeledTreeAlt[l_List]:=Module[{m=Range[Length[l]+2],x,i},TreeGraph[Append[Table[x=Min[Complement[m,Drop[l,i-1]]];m=Complement[m,{x}];
UndirectedEdge@@Sort[{x,l[[i]]}],{i,Length[l]}],UndirectedEdge@@Sort[m]]]]/;Complement[l,Range[Length[l]+2]]=={};

DTSpectrumFromOmAtt[Mat_,Cvec_,Nvec_]:=Module[{n,Nvec0,Cvec0,Ind,Li},
Li={};
Do[Nvec0=Table[n[i],{i,Length[Mat]}];
If[Plus@@Nvec0>0,Cvec0=Cvec-Plus@@(Cvec Nvec0)/Plus@@Nvec0;
Ind=AttractorTreeFormula[Mat,Cvec0,Nvec0]/.y->y$;
AppendTo[Li,Omb[Nvec0,y_]->Ind]],
##]&@@Table[{n[i],0,Nvec[[i]]},{i,Length[Mat]}];Li];

TrivialStackInvariant[Mat_,Cvec_,Nvec_]:=Simplify[HiggsGToOmb[JoyceFormula[Mat,Cvec,0Cvec,HiggsG[Nvec,y]]]/.{Omb[gam_,y_]:>1/;Plus@@gam==1}];

GaugeMotive[Nvec_,y_]:=Product[y^(2Nvec[[i]]^2)Product[1-y^(-2j),{j,Nvec[[i]]}],{i,Length[Nvec]}];


(* ::Section:: *)
(*Non-commutative DT invariants*)


PlethysticExp[f_,Nn_]:=Exp[Sum[(f/.{x[i_]:>x[i]^k,y->y^k})/k,{k,1,Nn}]];

PlethysticLog[f_,Nn_]:=Sum[MoebiusMu[k](Log[f]/.{x[i_]:>x[i]^k,y->y^k})/k,{k,1,Nn}];

FramedDSZ[Mat_,Framing_]:=ArrayFlatten[{{{{0}},{Framing}},{-Transpose[{Framing}],Mat}}];

HiggsedDSZ[Mat_,i_,j_]:=Module[{Mat1},Mat1=Table[Mat[[k,l]]+If[k==i&&k!=l,Mat[[j,l]],If[l==i&&k!=l,Mat[[k,j]],0]],{k,Length[Mat]},{l,Length[Mat]}];
Drop[Mat1,{j},{j}]];

ConnectedQuiverQ[Mat_,Nvec_]:=Module[{Nvec0,Mat1},
Nvec0=Map[#!=0&,Nvec];
Mat1=Abs[Transpose[Pick[Transpose[Pick[Mat,Nvec0]],Nvec0]]];
ConnectedGraphQ[AdjacencyGraph[Mat1+Transpose[Mat1]]]
];

FramedFI[Nvec_]:=Module[{Cvec0,Nvec0},
Nvec0=Flatten[{1,Nvec}];Cvec0=Flatten[{$QuiverPerturb1,Table[RandomInteger[{-$QuiverPerturb1,$QuiverPerturb1}]/$QuiverPerturb1,{i,Length[Nvec]}]}];
Cvec0-(Plus@@(Cvec0 Nvec0)/Plus@@Nvec0)ConstantArray[1,Length[Nvec0]]];

FramedHeightMatrix[hMat_, Arrows_ : {}] := Module[
{fMat = Join[{Array[{} &, Length[hMat] + 1]}, Join[{{}}, #] & /@ hMat]}, 
(arr |-> fMat[[arr[[1]] + 1, arr[[2]] + 1]] = Append[fMat[[arr[[1]] + 1, arr[[2]] + 1]], arr[[3]]]) /@ Arrows; 
fMat];

D6Framing[hMat_,i_]:={Table[If[c==i,{0},{}],{c,Length[hMat]}],Table[{},{c,Length[hMat]}]};

D4Framing[hMat_,i_,j_,k_]:={Table[If[c==i,{(h3-hMat[[i,j,k]])/2},{}],{c,Length[hMat]}],Table[If[c==j,{-(h3-hMat[[i,j,k]])/2},{}],{c,Length[hMat]}]};

D4FramingDictionary[hMat_,Wp_,Wm_]:=D4FramingDictionary[hMat,ListPerfectMatchings[Wp,Wm]];

D4FramingDictionary[hMat_,Perfs_]:=With[{dualpoints=DualFan[hMat,Perfs]},
With[{extpoints=ExternalPoints[dualpoints]},
With[{perf=Perfs[[FirstPosition[dualpoints,extpoints[[#]]][[1]]]]&},
Array[z|->Intersection[
SymmetricDifference[perf[z],If[z==1,perf[Length[extpoints]],perf[z-1]]],
SymmetricDifference[If[z==Length[extpoints],perf[1],perf[z+1]],perf[z]]],
Length[extpoints]]]]];

EulerNorm[hMat_,Nvec_]:=Sum[Nvec[[i]]^2,{i,Length[hMat]}]-Sum[Length[hMat[[i,j]]]Nvec[[i]]Nvec[[j]],{i,Length[hMat]},{j,Length[hMat]}];

D4FramedNCDTSeries[hMat_,Wp_,Wm_,i_,j_,k_,Nn_]:=With[{perfs=ListPerfectMatchings[Wp,Wm]},
With[{dict=D4FramingDictionary[hMat,perfs],nbpoints=Length[ExternalPoints[DualFan[hMat,perfs]]]},
If[Head[FirstPosition[dict,{i,j,k}]]===Missing,Message[ToricFan::MissingArrow],
With[{corner=FirstPosition[dict,{i,j,k}][[1]]},
With[{w1=D[SideWeight[hMat,perfs,corner], #] & /@ {h1, h2},w2=D[SideWeight[hMat,perfs,If[corner==1,nbpoints,corner-1]], #] & /@ {h1, h2}},
With[{w=w1/Sqrt[Total[w1^2]]+(Sqrt[2]-0.4142) w2/Sqrt[Total[w2^2]]},
With[{weight=w[[1]] h1+w[[2]] h2},
NCDTSeriesFromCrystal[hMat,D4Framing[hMat,i,j,k],weight,Nn]]]]]]]];

D6FramedNCDTSeries[hMat_,Wp_,Wm_,i_,Nn_,weight_:-h1+h2/Sqrt[2],maxWeightIter_:4]:=
(If[!GeneralWeight[hMat,weight,Min[Nn,maxWeightIter]],Message[Weight::NotGeneral]];
With[{perfs=ListPerfectMatchings[Wp,Wm]},
With[{dfan=DualFan[hMat,perfs]},
With[{extpoints=ExternalPoints[dfan]},
FromCoefficientRules[FilterRules[
CoefficientRules[(FromCoefficientRules[CoefficientRules[
Normal[Series@@Join[{PlethysticExp[
With[{signs=Sign[Total[{D[weight,h1],D[weight,h2]} #]]&
/@({D[#,h1],D[#,h2]}&
/@Array[SideWeight[hMat,perfs,#]&,Length[extpoints]]),
dims=Array[DimensionVectors[hMat,DeleteDuplicates[Join[
perfs[[FirstPosition[dfan,extpoints[[#]]][[1]]]],
If[#==Length[extpoints],perfs[[FirstPosition[dfan,extpoints[[1]]][[1]]]],
perfs[[FirstPosition[dfan,extpoints[[#+1]]][[1]]]]]]]]&,
Length[extpoints]]},
With[{nbparts=Total[Array[If[signs[[#]]==-1,Length[dims[[#]]],0]&,Length[extpoints]]]},
((-y)^3-y (nbparts-2)+(nbparts-1)/y)/(1/y-y) 
Total[Array[pow|->((-y)^(2 pow)-1) (Times@@Array[x[#]&,Length[hMat]])^pow,Floor[Nn/Length[hMat]]]]+
Total[Array[z|->If[signs[[z]]==-1,Array[k|->Array[kk|->
With[{vec=Total[Array[in|->If[in>=kk,dims[[z,in]],0],k-1]]},
If[Total[vec]==0,0,Total[Array[(
((-y)^(2 (#-1+vec[[i]]))-1) 
(Times@@Array[nod|->If[vec[[nod]]==1,x[nod],1],Length[hMat]]) 
(Times@@Array[nod|->x[nod],Length[hMat]])^(#-1))&,
Floor[(Nn-Total[vec])/Length[hMat]]+1]]]]+
With[{vec=Total[Array[in|->If[in<kk||in>=k,dims[[z,in]],0],Length[dims[[z]]]]]},
If[Total[vec]==0,0,Total[Array[(
((-y)^(2 (#-1+vec[[i]]))-1) 
(Times@@Array[nod|->If[vec[[nod]]==1,x[nod],1],Length[hMat]]) 
(Times@@Array[nod|->x[nod],Length[hMat]])^(#-1))&,
Floor[(Nn-Total[vec])/Length[hMat]]+1]]]],k-1],
Length[dims[[z]]]],0],Length[extpoints]],3]]],Nn]},
Array[{x[#],0,Nn}&,Length[hMat]]]],
{x[i]}]/.{({x_}->z_)->({x}->(-y)^(-x)z)},
{x[i]}]/.{x[var_]->Subscript[x,var]})
NCDTSeriesFromCrystal[hMat,D6Framing[hMat,i],weight,Nn],
Array[Subscript[x,#]&,Length[hMat]]],
pows_/;Total[pows]<=Nn],
Array[Subscript[x,#]&,Length[hMat]]]]]]);

NCDTSeriesFromCrystal[hMat_,fMat_,theta_,phi_,Nn_]:=NCDTSeriesFromCrystal[hMat,fMat,Cos[theta]*(Cos[phi]*h1+Sin[phi]*h2)+Sin[theta]*h3,Nn];

NCDTSeriesFromCrystal[hMat_,fMat_,actionWeight_,Nn_]:=Module[{A,A1,Z,CrysLi,Crys,Nvec},
Z=1;CrysLi={{}};
Do[A=GrowCrystalList[hMat,fMat,CrysLi];
Z+=Sum[Nvec=CrystalDim[Length[hMat],Crys];(-y)^CrystalWeight[hMat,fMat,actionWeight,Crys]
Product[Subscript[x,k]^Nvec[[k]],{k,Length[hMat]}],{Crys,A}];
CrysLi=A,{l,Nn}];
Plus@@MonomialList[Expand[Z],Table[Subscript[x,k],{k,Length[hMat]}]]];

UnrefinedSeriesFromCrystal[hMat_,fMat_,Nn_]:=Module[{A,A1,Z,CrysLi,Crys,Framing,Nvec},
Framing=Table[Length[fMat[[1,i]]]-Length[fMat[[2,i]]],{i,Length[hMat]}];
Z=1;CrysLi={{}};
Do[A=GrowCrystalList[hMat,fMat,CrysLi];
Z+=Sum[Nvec=CrystalDim[Length[hMat],Crys];(-y)^(Sum[Framing[[k]] Nvec[[k]],{k,Length[hMat]}]-EulerNorm[hMat,Nvec])
Product[Subscript[x,k]^Nvec[[k]],{k,Length[hMat]}],{Crys,A}];
CrysLi=A,{l,Nn}];
Plus@@MonomialList[Expand[Z],Table[Subscript[x,k],{k,Length[hMat]}]]];

NCDTSeriesFromOmS[Mat_,Framing_,Nmin_,Nmax_]:=Module[{n,Cvec,Cvec0,Ind,Mat1,Nvec,Dim},
Mat1=FramedDSZ[Mat,Framing];Dim=1;
Sum[Nvec=Flatten[{Dim,Table[n[i],{i,Length[Mat]}]}];
If[ConnectedQuiverQ[Mat1,Nvec],
Cvec0=Flatten[{$QuiverPerturb1,Table[RandomInteger[{-$QuiverPerturb1,$QuiverPerturb1}]/$QuiverPerturb1,{i,Length[Mat]}]}];
Cvec=Cvec0-Plus@@(Cvec0 Nvec)/Plus@@Nvec;
Ind=CoulombBranchFormula[Mat1,Cvec,Nvec];
Simplify[Ind]Product[Subscript[x,i]^n[i],{i,Length[Mat]}],0],
##]&@@ ({n[#],Nmin[[#]],Nmax[[#]]}&/@Range[Length[Mat]])];

NCDTSeriesFromOmAtt[Mat_,Framing_,Nmin_,Nmax_]:=Module[{n,Cvec,Cvec0,Ind,Mat1,Nvec,Dim},
Mat1=FramedDSZ[Mat,Framing];Dim=1;
Sum[Nvec=Flatten[{Dim,Table[n[i],{i,Length[Mat]}]}];
If[ConnectedQuiverQ[Mat1,Nvec],
Cvec0=Flatten[{$QuiverPerturb1,Table[RandomInteger[{-$QuiverPerturb1,$QuiverPerturb1}]/$QuiverPerturb1,{i,Length[Mat]}]}];
Cvec=Cvec0-Plus@@(Cvec0 Nvec)/Plus@@Nvec;
Ind=FlowTreeFormula[Mat1,Cvec,Nvec];
Simplify[Ind]Product[Subscript[x,i]^n[i],{i,Length[Mat]}],0],
##]&@@ ({n[#],Nmin[[#]],Nmax[[#]]}&/@Range[Length[Mat]])];

BondFactor[hMat_,i_,j_,z_]:=Product[z+hMat[[j,i,k]],{k,Length[hMat[[j,i]]]}]/Product[z-hMat[[i,j,k]],{k,Length[hMat[[i,j]]]}];

ChargeFunction[hMat_,fMat_,Crys_,i_,z_]:=Product[z-r,{r,fMat[[2,i]]}]/Product[z-f,{f,fMat[[1,i]]}]Product[BondFactor[hMat,Crys[[k,1]],i,z-Crys[[k,2]]],{k,Length[Crys]}];

AddToCrystal[hMat_,fMat_,i_,Crys_]:=Module[{Psi,FListDen,FList,ResidueList},
Psi=Factor[ChargeFunction[hMat,fMat,Crys,i,z]];
FListDen=Table[{i,z}/.Solve[f[[1]]==0,z][[1]],{f,Select[FactorList[Denominator[Psi]],D[#[[1]],z]!=0&]}];
FList=Table[z/.Simplify[Solve[f[[1]]==0,z][[1]]],{f,Select[FactorList[Psi/.h3->0],(#[[2]]==-1&&D[#[[1]],z]!=0)&]}];
ResidueList=Select[FListDen,MemberQ[FList,Simplify[#[[2]]/.h3->0]]&];
Complement[ResidueList,Crys]
];

(*AddToCrystal[hMat_,Framing_,i_,Crys_]:=Module[{Psi,FList,RootList,ResidueList},
Psi=Factor[ChargeFunction[hMat,Framing,Crys,i,z]];
FList=Drop[FactorList[Denominator[Psi]],1];
RootList=Table[{i,z}/.Solve[FList[[j,1]]==0,z][[1]],{j,1,Length[FList]}];
ResidueList=Table[!(Residue[Simplify[Psi/.h3->0],{z,(RootList[[j,2]]/.h3->0)}]===0),{j,Length[FList]}]/.h3->0;
Complement[Pick[RootList,ResidueList],Crys]
];*)

GrowCrystalList[hMat_,fMat_,CrysList_]:=Module[{Li,CrysList2},
CrysList2={};
Do[PrintTemporary["Adding atoms of type ",i];Do[
Li=AddToCrystal[hMat,fMat,i,Crys];
Do[AppendTo[CrysList2,Union[Append[Crys,atom]]],{atom,Li}]
,{Crys,CrysList}];
,{i,Length[hMat]}];
DeleteDuplicates[CrysList2]];

(* GrowCrystalList[hMat_,Framing_,CrysList_]:=Module[{Li,CrysList2,k},
CrysList2={};
Do[PrintTemporary["Adding atoms of type ",i];
Monitor[Do[(*PrintTemporary["Acting on crystal ",k];*)
Li=AddToCrystal[hMat,Framing,i,CrysList[[k]]];
Do[AppendTo[CrysList2,Union[Append[CrysList[[k]],Li[[l]]]]],{l,Length[Li]}];
,{k,Length[CrysList]}],k];
,{i,Length[hMat]}];
DeleteDuplicates[CrysList2]]; *)

CrystalDim[r_,Crys_]:=Module[{Li},Li=Table[Crys[[j,1]],{j,Length[Crys]}];Table[Count[Li,i],{i,r}]];

CrystalWeight[hMat_,fMat_,actionWeight_,Crys_]:= Sum[Sum[Sum[DirectedSign[actionWeight,lambda[[2]]+a-mu[[2]]],{a,hMat[[lambda[[1]],mu[[1]]]]}],{mu,Crys}],{lambda,Crys}]+Sum[Sum[DirectedSign[actionWeight,f-lambda[[2]]],{f,fMat[[1,lambda[[1]]]]}],{lambda,Crys}]+Sum[Sum[DirectedSign[actionWeight,lambda[[2]]-r],{r,fMat[[2,lambda[[1]]]]}],{lambda,Crys}];

DirectedSign[actionWeight_,lambda_]:=Sign[WeightScalarProduct[actionWeight,lambda]];

WeightScalarProduct[mu_,lambda_]:=Sum[D[mu, i] D[lambda, i], {i, {h1,h2,h3}}];

GeneralWeight[hMat_,weight_,Nn_:10]:=
With[{ws=(D[#,h1]h1+D[#,h2]h2)&/@Flatten[hMat]},
Module[{ret},ret=True;
Do[If[w=!=0&&WeightScalarProduct[w,weight]==0,
ret=False;Break[]],
{w,Expand[Total[ws #]]&/@(Flatten[Array[List,Array[Nn+1&,Length[ws]]],
Depth[Array[List,Array[Nn+1&,Length[ws]]]]-3]-1)}];
ret]];

PlotTiling[hMat_,Nn_,v_,Rang_,Shor_,Perf_:{}]:=Module[{ArrowList,ArrowList2,Labels,v1,v2},
(* produces a list of (color of endpoint, starting point, endpoint, iterating N times excluding arrows in Perf *)
If[Length[v]==2,{v1,v2}=v,{v1,v2}={{-1/2,Sqrt[3]/2},{1,0}}];
(* Print[v1,v2]; 
{v1,v2}={{-1/2,Sqrt[3]/2},{1,0}}; *)
ArrowList={{1,0,0}};
Labels=If[Length[$QuiverVertexLabels]==Length[hMat],$QuiverVertexLabels,Range[Length[hMat]]];
Do[ArrowList2=ArrowList;
Do[
If[Length[hMat[[ArrowList[[k,1]],j]]]>0,
Do[If[Count[Perf,{ArrowList[[k,1]],j,l}]==0,
AppendTo[ArrowList2,{j,ArrowList[[k,3]],ArrowList[[k,3]]+hMat[[ArrowList[[k,1]],j,l]]}]],
{l,Length[hMat[[ArrowList[[k,1]],j]]]}]],{j,Length[hMat]},{k,Length[ArrowList]}]/.{h3->0};
ArrowList=DeleteDuplicates[ArrowList2],{m,Nn}];
Graphics[Table[{Hue[ArrowList[[k,1]]/Length[hMat]],
Arrow[{v1 D[ArrowList[[k,2]],h1]+v2 D[ArrowList[[k,2]],h2],v1 D[ArrowList[[k,3]],h1]+v2 D[ArrowList[[k,3]],h2]},{Shor,Shor}],
Text[Style[Framed[Labels[[ArrowList[[k,1]]]],RoundingRadius->10],Black,Medium],v1 D[ArrowList[[k,3]],h1]+v2 D[ArrowList[[k,3]],h2]]},{k,Length[ArrowList]}],PlotRange->Rang,Frame->True,FrameTicks->None]
];

PlotTiling3D[hMat_,Nn_,v_,Rang_,Perf_:{}]:=Module[{ArrowList,ArrowList2,Labels,v1,v2,v3},
(* produces a list of (color of endpoint, starting point, endpoint, iterating N times excluding arrows in Perf *)
If[Length[v]==3,{v1,v2,v3}=v,{v1,v2,v3}={{0,1,0},{0,0,1},{1,0,0}}];
ArrowList={{1,0,0}};
Labels=If[Length[$QuiverVertexLabels]==Length[hMat],$QuiverVertexLabels,Range[Length[hMat]]];
Do[ArrowList2=ArrowList;
Do[
If[Length[hMat[[ArrowList[[k,1]],j]]]>0,
Do[If[Count[Perf,{ArrowList[[k,1]],j,l}]==0,
AppendTo[ArrowList2,{j,ArrowList[[k,3]],ArrowList[[k,3]]+hMat[[ArrowList[[k,1]],j,l]]}]],
{l,Length[hMat[[ArrowList[[k,1]],j]]]}]],{j,Length[hMat]},{k,Length[ArrowList]}];
ArrowList=DeleteDuplicates[ArrowList2],{m,Nn}];
Graphics3D[
Table[{Hue[ArrowList[[k,1]]/4],Arrow[{v1 D[ArrowList[[k,2]],h1]+v2 D[ArrowList[[k,2]],h2]+v3 D[ArrowList[[k,2]],h3],v1 D[ArrowList[[k,3]],h1]+v2 D[ArrowList[[k,3]],h2]+v3 D[ArrowList[[k,3]],h3]}],Text[Style[Labels[[ArrowList[[k,1]]]],Black,Medium],v1 D[ArrowList[[k,3]],h1]+v2 D[ArrowList[[k,3]],h2]+v3 D[ArrowList[[k,3]],h3]]},{k,Length[ArrowList]}],PlotRange->Rang]
];

PlotToricFan[Fan_]:=Module[{mx1,mx2,my1,my2},
mx1=Min[First[Transpose[Fan]]];mx2=Max[First[Transpose[Fan]]];my1=Min[Last[Transpose[Fan]]];my2=Max[Last[Transpose[Fan]]];Graphics[{Thick,Line[Append[Fan,First[Fan]]]},PlotRange->{{mx1-1/3,mx2+1/3},{my1-1/3,my2+1/3}},GridLines->{Range[mx1,mx2],Range[my1,my2]},Frame->True,FrameTicks->None]];

ListPerfectMatchings[Wp_,Wm_]:=With[{terms=Union[List@@Expand[Wp+Wm]]},
If[Length[Cases[terms,_Times]]>0,Message[Potential::sign]];
If[Length[Cases[terms,_Integer]]>0,Message[Potential::duplicate]];
If[OddQ[Length[terms]],Message[Potential::numberOfTerms]];
With[{
  monomials=Times@@#&/@terms,       
  nTerms=Length[terms],
  matchingSize=Length[terms]/2},
With[{fields=Union[Flatten[List@@#&/@monomials]]},
With[{
  fieldsOfTerm=Function[mono,Select[Range[Length[fields]],!FreeQ[mono,fields[[#]]]&]]/@monomials},
With[{
  termsOfField=Table[Select[Range[nTerms],MemberQ[fieldsOfTerm[[#]],f]&],{f,Length[fields]}]},
With[{maxCover=Max[1,Length/@termsOfField]},
Module[{search,matchings},
  search[chosen_,covered_]:=Module[{firstUncovered,nLeft},
    nLeft=matchingSize-Length[chosen];
    firstUncovered=FirstPosition[covered,False,{0},{1}][[1]];
    Which[
      firstUncovered==0,
        Scan[Sow[Sort[Join[chosen,#]]]&,Subsets[Complement[Range[Length[fields]],chosen],{nLeft}]],
      nLeft<=0||Count[covered,False]>nLeft maxCover,
        Null,
      True,
        Do[If[FreeQ[chosen,f],
          search[Append[chosen,f],ReplacePart[covered,Thread[termsOfField[[f]]->True]]]],
          {f,fieldsOfTerm[[firstUncovered]]}]]];
  matchings=If[IntegerQ[matchingSize],Reap[search[{},ConstantArray[False,nTerms]]][[2]],{}];
  matchings=If[matchings==={},{},Sort[DeleteDuplicates[First[matchings]]]];
  Map[fields[[#]]&,matchings,{2}]/.Phi[a_,b_,c_]:>{a,b,c}]]]]]]];

PerfectMatchingWeight[Perf_,hMat_]:=Module[{exprs,weight1,weight2},exprs={};
With[{perfWeight=Join[Array[Symbol["q"<>ToString[#]]&,Length[hMat]],{weight1,weight2,1}]},
For[i=1,i<=Length[hMat],i++,For[j=1,j<=Length[hMat[[i]]],j++,For[k=1,k<=Length[hMat[[i,j]]],k++,
If[ContainsAny[Perf,{{i,j,k}}],
AppendTo[exprs,Total[perfWeight Join[Array[If[#==j,1,0]&,Length[hMat]]+Array[If[#==i,-1,0]&,Length[hMat]],D[hMat[[i,j,k]],#]&/@{h1,h2,h3}]]==1],
AppendTo[exprs,Total[perfWeight Join[Array[If[#==j,1,0]&,Length[hMat]]+Array[If[#==i,-1,0]&,Length[hMat]],D[hMat[[i,j,k]],#]&/@{h1,h2,h3}]]==0]]]]];
With[{sol=Solve[And@@exprs,Join[Array[Symbol["q"<>ToString[#]]&,Length[hMat]-1],{weight1,weight2}]]},
If[Length[sol]!=1,Message[PerfectMatching::incoherentWeight],(weight1 h1+weight2 h2+h3)/.sol[[1]]]]]];

DualFan[hMat_,Wp_,Wm_]:=DualFan[hMat,ListPerfectMatchings[Wp,Wm]];

DualFan[hMat_,Perfs_]:=
With[{rpoints={D[#,h1],D[#,h2]}&/@(PerfectMatchingWeight[#,hMat]&/@Perfs)},
{diffs=(#-First[rpoints])&/@rpoints},
{den=LCM@@Denominator[Flatten[diffs]]},
Module[{basis},
basis=Select[Last[HermiteDecomposition[den diffs]],#=!={0,0}&];
If[Length[basis]<2,Message[ToricFan::Degenerate];Return[den diffs]];
If[Det[basis]<0,basis={basis[[1]],-basis[[2]]}];
With[
  {pts=(den diffs).Inverse[basis]},
  {corners=ExternalPoints[pts]},
  {n=Length[corners]},
  If[n<3,Message[ToricFan::Degenerate];Return[pts]];
  Module[{c,e,a,b,s,t,A,q,xs,K}, With[{cands=Flatten[Table[
c=corners[[i]];e=corners[[Mod[i,n]+1]]-c;e=e/GCD@@e;{a,b}=e;
{s,t}=ExtendedGCD[a,b][[2]];A={{s,t},{-b,a}};
q=(A.(#-c))&/@pts;
K=Max[Abs[q[[All,1]]]]+1;
Table[With[{qk=({#[[1]]+k #[[2]],#[[2]]})&/@q},
xs=qk[[All,1]];
{{Max[xs]-Min[xs],Max[qk[[All,2]]],Sort[DeleteDuplicates[qk]]},qk}],{k,-K,K}],
{i,n}],1]},
  Last[First[SortBy[cands,First]]]
]]]]];

ExternalPoints[Fan_]:=With[{mesh=ConvexHullMesh[Fan]},MeshCoordinates[mesh][[MeshCells[mesh,2][[1,1]]]]];

DimensionVectors[hMat_,Cut_]:=With[{nodes=Range[Length[hMat]]},
Module[{dims,queue,nextnodes,node},dims={};nextnodes={1};
While[Length[Flatten[dims]]<Length[nodes],
queue=CreateDataStructure["Queue"];
AppendTo[dims,{nextnodes[[1]]}];
queue["Push",nextnodes[[1]]];
nextnodes={};
While[!queue["EmptyQ"],node=queue["Pop"];
Do[If[ContainsNone[dims[[-1]],{i}],
If[Length[hMat[[node,i]]]>0,
If[Length[hMat[[node,i]]]==Length[Cases[Cut,{node,i,x_}]],
AppendTo[nextnodes,i],
AppendTo[dims[[-1]],i];
queue["Push",i]]]],{i,Length[hMat]}]];
nextnodes=Complement[nextnodes,Flatten[dims]]];
(li|->Array[If[ContainsAny[li,{#}],1,0]&,Length[hMat]])/@dims]];

ShortestCycleWeight[hMat_,node_,Cut_:{},maxIters_:10]:=Module[{queue,weight,w,n,count},
weight=0;count=0;queue=CreateDataStructure["Queue"];queue["Push",{0,node}];
While[(!queue["EmptyQ"])&&weight===0,{w,n}=queue["Pop"];
For[j=1,j<=Length[hMat[[n]]],j++,For[k=1,k<=Length[hMat[[n,j]]],k++,
If[ContainsNone[Cut,{{n,j,k}}],If[j==node,weight=w+hMat[[n,j,k]],queue["Push",{w+hMat[[n,j,k]],j}]]]]];
count++;
If[count>=maxIters,queue["DropAll"]]];
If[weight===0,Message[ShortestCycleWeight::noCycle],weight]];

SideWeight[hMat_,Wp_,Wm_,z_]:=SideWeight[hMat,ListPerfectMatchings[Wp,Wm],z];

SideWeight[hMat_,Perfs_,z_]:=With[{dualpoints=DualFan[hMat,Perfs]},
With[{extpoints=ExternalPoints[dualpoints]},
If[z>Length[extpoints],Message[ToricFan::CornerIndexLimit]];
With[{cut=DeleteDuplicates[Join[Perfs[[FirstPosition[dualpoints,extpoints[[z]]][[1]]]],
If[z==Length[extpoints],Perfs[[FirstPosition[dualpoints,extpoints[[1]]][[1]]]],
Perfs[[FirstPosition[dualpoints,extpoints[[z+1]]][[1]]]]]]]},
ShortestCycleWeight[hMat,1,cut]]]];

InternalSidePoints[unrefinedPoints_,side_]:=With[{points=ExternalPoints[unrefinedPoints],upoints=DeleteDuplicates[unrefinedPoints]},
If[side>Length[points],Message[ToricFan::CornerIndexLimit],
With[{s2=If[side==Length[points],1,side+1]},
Module[{count},count=0;
If[(points[[s2]]-points[[side]])[[1]]==0,If[(#-points[[side]])[[1]]==0,count++],
If[(points[[s2]]-points[[side]])[[2]]==0,If[(#-points[[side]])[[2]]==0,count++],
If[(#-points[[side]])[[1]]/(points[[s2]]-points[[side]])[[1]]==(#-points[[side]])[[2]]/(points[[s2]]-points[[side]])[[2]],count++]]]&
/@upoints;count-2]]]];



(* ::Subsection:: *)
(*Coulomb branch localization (G. Beaujard)*)


FindCollinearSolutions[Mat_,PMat_,RMat_,Cvec_,r_]:=Module[{Solution,m,RPMat,RCvec,Listvar,ListSign,eps,pa,CoulombHessian,MatSign,Eq,soN,Listimsol,Listrealsol,Listsign,Listcorrectsign},
m=Length[Cvec];
	If[Abs[Plus@@Cvec]>$QuiverPrecision,
		Print["CoulombIndexNum: c_i do not sum up to zero"]];
	RPMat=Table[Random[Integer,{1,1000}],{i,m},{j,m}];
	RPMat=5r/1000 Table[Which[
		i<j,RPMat[[i,j]],
		i>j,-RPMat[[j,i]],
		i==j,0],{i,m},{j,m}];
	RCvec=r/1000 Table[Random[Integer,{1,1000}],{i,m}];
	RCvec[[m]]=-Sum[RCvec[[i]],{i,m-1}];	
Listvar=Select[Flatten[Table[If[Mat[[i,j]]>0,u[i,j],{}],{i,m},{j,m}],1],Length[#]>0&];
ListSign=Flatten[Table[Table[eps[i],{i,Length[Listvar]}],##]&@@Table[{eps[j],-1,1,2},{j,Length[Listvar]}],Length[Listvar]-1];
pa=1;
PrintTemporary["Solving with assuming signs " ,Dynamic[pa],"/",Length[ListSign]];
Solution=Select[Table[
If[$QuiverVerbose,PrintTemporary["Solving with assuming signs " ,ListSign[[pa]]," for ",Listvar];];
       CoulombHessian=Table[If[i==j,Sum[If[i==k,0,(Mat[[i,k]])(z[i]-z[k]+RMat[[i,k]]r)/Abs[z[i]-z[k]+RMat[[i,k]]r]^3],{k,1,m}],-(Mat[[i,j]])(z[i]-z[j]+RMat[[i,j]]r)/Abs[z[i]-z[j]+RMat[[i,j]]r]^3],{i,1,m-1},{j,1,m-1}];
MatSign=Table[If[Mat[[i,j]]>0,ListSign[[pa]][[Position[Listvar,u[i,j]][[1,1]]]],If[Mat[[i,j]]<0,-ListSign[[pa]][[Position[Listvar,u[j,i]][[1,1]]]],0]],{i,m},{j,m}];
	  Eq=Flatten[{Table[Sum[If[i==j,0,
        (PMat[[i,j]]+RPMat[[i,j]])/(z[i]-z[j]+RMat[[i,j]]r) MatSign[[i,j]]],{j,Length[Cvec]}]
        -Cvec[[i]]-RCvec[[i]],{i,m}]==0,z[m]==0}];
	  soN=NSolve[Eq,Table[z[i],{i,m}],WorkingPrecision->20];
	  Listimsol=Table[Chop[Im[Table[z[i],{i,m}]/.soN[[j]]]],{j,Length[soN]}];
	  Listrealsol=Flatten[Position[Listimsol,Table[0,{i,m}]]];
	  Listsign=Table[Table[MatSign[[i,j]](z[i]-z[j]+r RMat[[i,j]])>=0,{i,m},{j,m}]/.{z[i_]:>Re[z[i]]}/.soN[[Listrealsol[[k]]]],{k,Length[Listrealsol]}];
	  Listcorrectsign=Flatten[Position[Listsign,Table[True,{i,m},{j,m}]]];
	  If[Length[Listcorrectsign]>=1,
	 If[$QuiverVerbose,Print["Sign: ",ListSign[[pa]]," gives ",Length[Listcorrectsign]," solutions " ,Table[Table[z[i],{i,m}]/.soN[[Listrealsol[[Listcorrectsign[[k]]]]]],{k,Length[Listcorrectsign]}]  ," with sign(det)=",
		Table[Sign[Det[(CoulombHessian/.{z[i_]:>Re[z[i]]}/.
			soN[[Listrealsol[[Listcorrectsign[[j]]]]]])]],{j,Length[Listcorrectsign]}]];];
  {Table[Table[z[i],{i,m}]/.soN[[Listrealsol[[Listcorrectsign[[k]]]]]],{k,Length[Listcorrectsign]}],
		Table[Sign[Det[(CoulombHessian/.{z[i_]:>Re[z[i]]}/.
			soN[[Listrealsol[[Listcorrectsign[[j]]]]]])]],{j,Length[Listcorrectsign]}]}]
		,{pa,1,Length[ListSign]}]
,Length[#]>0&
    ];
(*output : List of solutions {{z[i]\[Rule]#}},{Sign(Det(Hessian))}*)
Solution
];

ListClusters[ListPos_,r_]:=Module[{Li,sol,m},
m=Length[ListPos];
sol=Table[z[i]->ListPos[[i]],{i,m}];
Li=Sort[Table[{{i},z[i]},{i,m}]/.sol,#1[[2]]<#2[[2]]&];
Do[
If[(Li[[m-i,2]]-Li[[m-i+1,2]])^2<r^2,
Li=Delete[(Li/.{Li[[m-i]]->{Union[Li[[m-i,1]],Li[[m-i+1,1]]],Li[[m-i,2]]} }),m-i+1];];
,{i,m-1}];
(*output: list of clusters in which square distances are less than r *)
Select[Table[Li[[i,1]],{i,Length[Li]}],Length[#]>1&]
];

CoulombIndexResidue[ListSol_,Mat_,RMat_,r_,y_]:=Module[{m,pa,ListRes,MatSign,Res,Sing,ListPole,Sol,Z,listvar,Rp,Pole,TruePole,TrueRp,CoulombHessian,Sigma,sup},
pa=1;
PrintTemporary["Computing Residue " ,Dynamic[pa],"/",Length[ListSol]];
m=Length[RMat];
Rp={u[i_]:>Exp[z[i]],y^a_:>Exp[a r]};
Z=u[m]/Product[u[i],{i,m}]/(y-1/y)^(m-1) Product[If[Mat[[i,j]]>0,(-(y^RMat[[i,j]]u[i]/u[j]/y-y)/(y^RMat[[i,j]]u[i]/u[j]-1))^Mat[[i,j]],(-(y^RMat[[j,i]]u[j]/u[i]/y-y)/(y^RMat[[j,i]]u[j]/u[i]-1))^Mat[[j,i]]],{i,m-1},{j,i+1,m}]//Simplify;
ListPole=Flatten[{Table[u[i],{i,m-1}],Table[If[Mat[[i,j]]>0,(y^RMat[[i,j]]u[i]-u[j]),(y^RMat[[j,i]]u[j]-u[i])],{i,m-1},{j,i+1,m}]}];
      ListRes=Table[
Sol=Table[z[i]->ListSol[[pa,1,k,i]],{i,m}];
Pole[1]={{{},(#/D[#,u[1]]//Simplify)&/@Select[ListPole,!(D[#,u[1]]===0)&],ListPole}};
Do[
Sigma[va]=Table[((1-#)&/@((Pole[va][[i,2]]/u[va]//Simplify)/.Rp))/.Exp[x_]:>-x//Simplify,{i,Length[Pole[va]]}];
TruePole=Table[sup={};
Do[If[(Sigma[va][[j,i]]/.Sol)<0,AppendTo[sup,{i}]],{i,Length[Sigma[va][[j]]]}];
Delete[Pole[va][[j,2]],sup]
,{j,Length[Sigma[va]]}];
TrueRp=(Flatten[Solve[#==0,u[va]]]&/@#)&/@TruePole;
Pole[va+1]=Flatten[Table[{Union[TrueRp[[j,i]],Pole[va][[j,1]]],DeleteDuplicates[(#/D[#,u[va+1]]//Simplify)&/@Select[Select[Pole[va][[j,3]]/.TrueRp[[j,i]],!(#===0)&],!(D[#,u[va+1]]===0)&]],Pole[va][[j,3]]/.TrueRp[[j,i]]},{j,Length[TrueRp]},{i,Length[TrueRp[[j]]]}],1];
,{va,m-1}];
Do[Res[i]=Z,{i,Length[Pole[m]]}];
Do[
Do[Res[k]=Residue[Res[k],{u[i],(u[i]/.Pole[m][[k,1]])}],{i,m-1}];
,{k,Length[Pole[m]]}];
Table[Res[i],{i,Length[Pole[m]]}]
,{pa,Length[ListSol]},{k,Length[ListSol[[pa,1]]]}];
(*Print["Sign which contribute:",Table[CoulombSign[[i,1]],{i,Length[CoulombSign]}]];*)
(* return list of residues *)
Table[Table[ListSol[[i,2,k]]ListRes[[i,k]],{k,Length[ListSol[[i,2]]]}],{i,Length[ListSol]}]//Simplify
];

ExtendedCoulombIndex[Mat_,PMat_,RMat_,Cvec_,r_,y_]:=Module[{ListSol,ResList,ResReg,m,Cluster},
m=Length[Mat];
ListSol=FindCollinearSolutions[Mat,PMat,RMat,Cvec,r];
ResList=CoulombIndexResidue[ListSol,Mat,RMat,r,y];
Cluster=Table[ListClusters[ListSol[[i,1,j]],10r],{i,Length[ListSol]},{j,Length[ListSol[[i,1]]]}];
ResReg=SortBy[Gather[Flatten[Table[{Cluster[[i,j]],i,j},{i,Length[Cluster]},{j,Length[Cluster[[i]]]}],1],First[#1]==First[#2]&],Length[#[[1,1]]]&];
Do[Print[Subscript["I",If[Length[ResReg[[i,1,1]]]==0,"reg",ResReg[[i,1,1]]]]," = ",Sum[Plus@@ResList[[ResReg[[i,j,2]],ResReg[[i,j,3]]]],{j,Length[ResReg[[i]]]}]//Simplify];,{i,Length[ResReg]}];
Print[Subscript["I","tot"]," = ",Plus@@Flatten[ResList]//Simplify];
(*Return list of contribution by cluster type*)
Table[Sum[Plus@@ResList[[ResReg[[i,j,2]],ResReg[[i,j,3]]]],{j,Length[ResReg[[i]]]}]//Factor,{i,Length[ResReg]}]
];

CoulombBranchResidue[ListSol_,Mat_,RMat_,Nvec_,r_,y_]:=Module[{m,pa,ListRes,MatSign,Res,Sing,ListPole,Sol,Z,listvar,Rp,Pole,TruePole,TrueRp,CoulombHessian,Sigma,sup},
pa=1;
PrintTemporary["Computing Residue " ,Dynamic[pa],"/",Length[ListSol]];
m=Length[RMat];
listvar=Flatten[Table[{i,j},{i,m},{j,Nvec[[i]]}],1];
Rp={u[i_,j_]:>Exp[z[i,j]],y^a_:>Exp[a r]};
Z=1/Product[Nvec[[i]]!,{i,m}] Product[-(u[i,j]-u[i,k])^2/(u[i,j]/y-u[i,k] y)/(u[i,k]/y-u[i,j] y),{i,m},{j,Nvec[[i]]-1},{k,j+1,Nvec[[i]]}]u[m,Nvec[[m]]]/Product[u[i,j],{i,m},{j,Nvec[[i]]}]/(y-1/y)^(Plus@@Nvec-1) Product[If[Mat[[i,j]]>0,(-(y^RMat[[i,j]]u[i,k]/u[j,l]/y-y)/(y^RMat[[i,j]]u[i,k]/u[j,l]-1))^Mat[[i,j]],(-(y^RMat[[j,i]]u[j,l]/u[i,k]/y-y)/(y^RMat[[j,i]]u[j,l]/u[i,k]-1))^Mat[[j,i]]],{i,m-1},{j,i+1,m},{k,Nvec[[i]]},{l,Nvec[[j]]}]//Simplify;
ListPole=Flatten[{Delete[Table[u[i,k],{i,m},{k,Nvec[[i]]}],{m,Nvec[[m]]}],Table[If[Mat[[i,j]]>0,(y^RMat[[i,j]]u[i,k]-u[j,l]),(y^RMat[[j,i]]u[j,l]-u[i,k])],{i,m-1},{j,i+1,m},{k,Nvec[[i]]},{l,Nvec[[j]]}]}];
      ListRes=Table[
Sol=Flatten[Table[z[i,j]->ListSol[[pa,1,k,Sum[Nvec[[l]],{l,i-1}]+j]],{i,m},{j,Nvec[[i]]}]];
Pole[1,1]={{{},(#/D[#,u[1,1]]//Simplify)&/@Select[ListPole,!(D[#,u[1,1]]===0)&],ListPole}};
Do[
Sigma[listvar[[va,1]],listvar[[va,2]]]=Table[((1-#)&/@((Pole[listvar[[va,1]],listvar[[va,2]]][[i,2]]/u[listvar[[va,1]],listvar[[va,2]]]//Simplify)/.Rp))/.Exp[x_]:>-x//Simplify,{i,Length[Pole[listvar[[va,1]],listvar[[va,2]]]]}];
TruePole=Table[sup={};
Do[If[(Sigma[listvar[[va,1]],listvar[[va,2]]][[j,i]]/.Sol)<0,AppendTo[sup,{i}]],{i,Length[Sigma[listvar[[va,1]],listvar[[va,2]]][[j]]]}];
Delete[Pole[listvar[[va,1]],listvar[[va,2]]][[j,2]],sup]
,{j,Length[Sigma[listvar[[va,1]],listvar[[va,2]]]]}];
TrueRp=(Flatten[Solve[#==0,u[listvar[[va,1]],listvar[[va,2]]]]]&/@#)&/@TruePole;
Pole[listvar[[va+1,1]],listvar[[va+1,2]]]=Flatten[Table[{Union[TrueRp[[j,i]],Pole[listvar[[va,1]],listvar[[va,2]]][[j,1]]],DeleteDuplicates[(#/D[#,u[listvar[[va+1,1]],listvar[[va+1,2]]]]//Simplify)&/@Select[Select[Pole[listvar[[va,1]],listvar[[va,2]]][[j,3]]/.TrueRp[[j,i]],!(#===0)&],!(D[#,u[listvar[[va+1,1]],listvar[[va+1,2]]]]===0)&]],Pole[listvar[[va,1]],listvar[[va,2]]][[j,3]]/.TrueRp[[j,i]]},{j,Length[TrueRp]},{i,Length[TrueRp[[j]]]}],1];
,{va,Length[listvar]-1}];
Do[Res[i]=Z,{i,Length[Pole[m,Nvec[[m]]]]}];
Do[
Do[Res[k]=Residue[Res[k],{u[i,j],(u[i,j]/.Pole[m,Nvec[[m]]][[k,1]])}],{i,m-1},{j,Nvec[[i]]}];
Do[Res[k]=Residue[Res[k],{u[m,j],(u[m,j]/.Pole[m,Nvec[[m]]][[k,1]])}],{j,Nvec[[m]]-1}];
,{k,Length[Pole[m,Nvec[[m]]]]}];
Table[Res[i],{i,Length[Pole[m,Nvec[[m]]]]}]
,{pa,Length[ListSol]},{k,Length[ListSol[[pa,1]]]}];
(*Print["Sign which contribute:",Table[CoulombSign[[i,1]],{i,Length[CoulombSign]}]];*)
(* return list of residues *)
Table[Table[ListSol[[i,2,k]]ListRes[[i,k]],{k,Length[ListSol[[i,2]]]}],{i,Length[ListSol]}]//Simplify
];

CoulombBranchFormulaNum[Mat_,PMat_,RMat_,Cvec_,Nvec_,r_,y_]:=Module[{ListSol,ResList,ResReg,m,Cluster,MatAb,CvecAb,RMatAb,RdMat,PMatAb},
m=Length[Mat];
CvecAb=Flatten[Table[Cvec[[i]],{i,m},{k,Nvec[[i]]}]];
MatAb=Flatten[Table[Flatten[Table[Mat[[j,i]],{i,m},{k,Nvec[[i]]}]],{j,m},{l,Nvec[[j]]}],1];
RMatAb=Flatten[Table[Flatten[Table[RMat[[j,i]],{i,m},{k,Nvec[[i]]}]],{j,m},{l,Nvec[[j]]}],1];
RdMat=RandomInteger[{-500,500},{Plus@@Nvec,Plus@@Nvec}];
PMatAb=MatAb(*+(RdMat-Transpose[RdMat])/100 10 r*);
ListSol=FindCollinearSolutions[MatAb,PMatAb,RMatAb,CvecAb,r];
ResList=CoulombBranchResidue[ListSol,Mat,RMat,Nvec,r,y];
Cluster=Table[ListClusters[ListSol[[i,1,j]],20r],{i,Length[ListSol]},{j,Length[ListSol[[i,1]]]}];
ResReg=SortBy[Gather[Flatten[Table[{Cluster[[i,j]],i,j},{i,Length[Cluster]},{j,Length[Cluster[[i]]]}],1],First[#1]==First[#2]&],Length[#[[1,1]]]&];
Do[Print[Subscript["I",If[Length[ResReg[[i,1,1]]]==0,"reg",ResReg[[i,1,1]]]]," = ",Sum[Plus@@ResList[[ResReg[[i,j,2]],ResReg[[i,j,3]]]],{j,Length[ResReg[[i]]]}]//Simplify];,{i,Length[ResReg]}];
Print[Subscript["I","tot"]," = ",Plus@@Flatten[ResList]//Simplify];
(*Return list of contribution by regime*)
Table[Sum[Plus@@ResList[[ResReg[[i,j,2]],ResReg[[i,j,3]]]],{j,Length[ResReg[[i]]]}]//Simplify,{i,Length[ResReg]}]
];



(* ::Section:: *)
(*Misc. Utilities*)


(* utilities *)

LinearToMultiplicativeWeight[weight_, rules_] := Times @@ (Power[#[[2]], D[weight, #[[1]]]] & /@ rules) Power[y', weight /. (#[[1]] -> 0 & /@ rules)];

SeriesFromInvariants[invariants_, simplify_ : True] := 
  Total[KeyValueMap[{nv, coef} |-> 
     If[simplify, Simplify[coef], coef] Times @@ 
       MapIndexed[Subscript[x, #2[[1]]]^#1 &, nv], 
    Select[invariants, # =!= 0 &]]];

CanonicalPartitionForm[expr_, variables_, simplify_: True] := 
  FromCoefficientRules[
   MapAt[If[simplify,Simplify,Identity], 
    CoefficientRules[expr, 
     Subscript[x, #] & /@ Range[variables]], {All, 2}], 
   Subscript[x, #] & /@ Range[variables]];

SymmetryFactor[pa_]:=Length[Permutations[pa]]/Length[pa]!;

OmTRat[gam_,y_]:=DivisorSum[GCD@@gam,(y-1/y)/#/(y^#-1/y^#)OmT[gam/#,y^#]&];

SimplifyOmSbasis[f_]:=f/.{OmS[gam_,y__]:> If[Length[$QuiverOmSbasis]==0,
     If[$QuiverOmSbasis==0,OmS[gam,y],$QuiverOmSbasis],
     $QuiverOmSbasis[[Tr[Position[gam,1]]]]]/; (Plus@@gam==1)};

SimplifyOmSmultbasis[f_]:=f/.{OmS[gam_,y_]:>0/; (Plus@@gam>1)&& 
          (Union[gam]=={0,Plus@@gam}) && ($QuiverOmSbasis!=0)};
          
SimplifyOmAttbasis[f_]:=f/.{OmAtt[gam_,y_]:>1/;Plus@@gam==1,OmAtt[gam_,y_]:>0/; Count[gam,0]==Length[gam]-1};
          
SwapFugacity[f_]:=f /. {OmS[gam_,y^n_]->OmS[gam,y^n,t^n],OmS[gam_,y]->OmS[gam,y,t]};

DropFugacity[f_]:=f /. {OmS[gam_,y_,t_]->OmS[gam,t]};

TestNoLoop[Mat_,Li_]:=Module[{m,MatProd,ListPerm},
	m=Length[Li];
    Which[
	  $QuiverOmSbasis==0,False,
      m==1,False,
      m==2,True,
      $QuiverNoLoop,True,
      !$QuiverTestLoop,False,
      $QuiverTestLoop,
	    MatProd=Table[Sum[Li[[i,k]]Li[[j,l]]Mat[[k,l]],{k,Length[Mat]},{l,Length[Mat]}],{i,m},{j,m}];
	    ListPerm=Permutations[Range[m]];
	    Or@@Table[And@@Flatten[Table[MatProd[[ListPerm[[i,j]],ListPerm[[i,k]]]]>=0,{j,m},{k,j+1,m}]],{i,Length[ListPerm]}]
	]
];

TestNoFullLoop[Mat_,Li_]:=Module[{m,MatProd,ListSubsets,ListComplements},
	m=Length[Li];
    Which[
      $QuiverOmSbasis==0,False,
      m==1,False,
      m==2,True,
      $QuiverNoLoop,True,
      !$QuiverTestLoop,False,
      $QuiverTestLoop,
	    MatProd=Table[Sum[Li[[i,k]]Li[[j,l]]Mat[[k,l]],{k,Length[Mat]},{l,Length[Mat]}],{i,m},{j,m}];
	    ListSubsets=Subsets[Range[m],{1,m-1}];
        ListComplements=Map[Complement[Range[m],#]&,ListSubsets];
	    Or@@Table[And@@Flatten[
                  Table[MatProd[[ListSubsets[[i,j]],ListComplements[[i,k]]]]>0,
                    {j,Length[ListSubsets[[i]]]},{k,Length[ListComplements[[i]]]}]]
                ,{i,Length[ListSubsets]}]
	]
];

CoulombHNoLoopToZero[Mat_,f_]:= f/.{CoulombH[Li_,gam_,y_]:>0/;TestNoLoop[Mat,Li]};

OmSNoLoopToZero[Mat_,f_]:= f /.{
      OmS[gam_,y_]:>0 /;TestNoLoop[Mat,
         Select[Table[If[j==i,gam[[j]],0],{j,Length[gam]},{i,Length[gam]}],#!=Table[0,{i,Length[Mat]}]&]]};

OmAttNoLoopToZero[Mat_,f_]:= f /.{
      OmAtt[gam_,y_]:>0 /;TestNoLoop[Mat,
         Select[Table[If[j==i,gam[[j]],0],{j,Length[gam]},{i,Length[gam]}],#!=Table[0,{i,Length[Mat]}]&]]};

OmTNoLoopToZero[Mat_,f_]:= f /.{
     OmT[gam_,y_]:>0 /;TestNoLoop[Mat,
         Select[Table[If[j==i,gam[[j]],0],{j,Length[gam]},{i,Length[gam]}],#!=Table[0,{i,Length[Mat]}]&]]};

	
EvalCoulombH3[Mat_,f_]:=f/.{CoulombH[Li_,gam_,y_]:>If[(Length[Li]==3)&&gam=={1,1,1},Module[{Mat3},
	Mat3=Table[Sum[Li[[i,k]]Li[[j,l]]Mat[[k,l]],{k,Length[Mat]},{l,Length[Mat]}],
      {i,Length[Li]},{j,Length[Li]}];
	If[((Mat3[[1,2]]>0)&&(Mat3[[2,3]]>0)&&(Mat3[[3,1]]>0)
		&&(Mat3[[1,2]]<=Mat3[[2,3]]+Mat3[[3,1]])
	    &&(Mat3[[2,3]]<=Mat3[[1,2]]+Mat3[[3,1]]) 
        &&(Mat3[[3,1]]<=Mat3[[1,2]]+Mat3[[2,3]]))||
	  ((Mat3[[1,2]]<0)&&(Mat3[[2,3]]<0)&&(Mat3[[3,1]]<0)
		&&(-Mat3[[1,2]]<=-Mat3[[2,3]]-Mat3[[3,1]])
	    &&(-Mat3[[2,3]]<=-Mat3[[1,2]]-Mat3[[3,1]]) 
        &&(-Mat3[[3,1]]<=-Mat3[[1,2]]-Mat3[[2,3]])),
	-2/(y-1/y)^2(1+(-1)^($QuiverMultiplier (Mat3[[1,2]]+Mat3[[2,3]]+Mat3[[3,1]])))/2 
	+(y+1/y)/(y-1/y)^2(1-(-1)^($QuiverMultiplier (Mat3[[1,2]]+Mat3[[2,3]]+Mat3[[3,1]])))/2,0]],CoulombH[Li,gam,y]]};

(* SubDSZ[Mat_,Li_]:=
	Table[Sum[Li[[i,k]]Li[[j,l]]Mat[[k,l]],{k,Length[Mat]},{l,Length[Mat]}],
      {i,Length[Li]},{j,Length[Li]}]; *)
      
SubDSZ[Mat_,PMat_,Cvec_,Li_]:=
{Table[Sum[Li[[i,k]]Li[[j,l]]Mat[[k,l]],{k,Length[Mat]},{l,Length[Mat]}],
      {i,Length[Li]},{j,Length[Li]}],
      Table[Sum[Li[[i,k]]Li[[j,l]]PMat[[k,l]],{k,Length[PMat]},{l,Length[PMat]}],
      {i,Length[Li]},{j,Length[Li]}],
      Table[Sum[Li[[i,k]] Cvec[[k]],{k,Length[Cvec]}],{i,Length[Li]}]
};      

OmToOmb[f_]:=f/. {Om[gam_,y_]:>DivisorSum[GCD@@gam,(y-1/y)/(y^#-1/y^#)/# MoebiusMu[#] Omb[gam/#,y^#]&]};

OmbToOm[f_]:=f/. {Omb[gam_,y_]:>DivisorSum[GCD@@gam,(y-1/y)/(y^#-1/y^#)/# Om[gam/#,y^#]&]};

OmAttToOmAttb[f_]:=f/. {OmAtt[gam_,y_]:>DivisorSum[GCD@@gam,(y-1/y)/(y^#-1/y^#)/# MoebiusMu[#] OmAttb[gam/#,y^#]&]};

OmAttbToOmAtt[f_]:=f/. {OmAttb[gam_,y_]:>DivisorSum[GCD@@gam,(y-1/y)/(y^#-1/y^#)/# OmAtt[gam/#,y^#]&]};

ListSubQuivers[Nvec_]:=Module[{k},Flatten[Table[k/@Range[Length[Nvec]],##]&@@({k[#],0,Nvec[[#]]}&/@Range[Length[Nvec]]),
	Length[Nvec]-1]];

(*ListAllPartitions[gam_]:=Module[{m,unit,Li},
	If[Plus@@gam==1, {{gam}},
		m=Max[Select[Range[Length[gam]],gam[[#]]>0&]];
        unit=Table[If[i==m,1,0],{i,Length[gam]}];        
	    Li=ListAllPartitions[gam-unit];
        Union[Map[Sort,
        Union[Flatten[
				Table[Union[Flatten[{{Flatten[{Li[[i]],{unit}},1]},
					    Table[
						  Table[If[j==k,Li[[i,j]]+unit,Li[[i,j]]]
						  ,{j,Length[Li[[i]]]}]
	                    ,{k,Length[Li[[i]]]}]}
                      ,1]]
				,{i,Length[Li]}],1]]
         ,1]]
	]
]*)

ListAllPartitions[gam_]:=Module[{m,unit,Li},
If[$QuiverOnlyMultipleBasisVector,
	 Select[If[Plus@@gam==1, {{gam}},
		m=Max[Select[Range[Length[gam]],gam[[#]]>0&]];
        unit=Table[If[i==m,1,0],{i,Length[gam]}];        
	    Li=ListAllPartitions[gam-unit];
       Union[Map[Sort,
        Union[Flatten[
				Table[Union[Flatten[{{Flatten[{Li[[i]],{unit}},1]},
					    Table[
						  Table[If[j==k,Li[[i,j]]+unit,Li[[i,j]]]
						  ,{j,Length[Li[[i]]]}]
	                    ,{k,Length[Li[[i]]]}]}
                      ,1]],{i,Length[Li]}],1]],1]]
	],TestMultipleBasisVector],
If[Plus@@gam==1, {{gam}},
		m=Max[Select[Range[Length[gam]],gam[[#]]>0&]];
        unit=Table[If[i==m,1,0],{i,Length[gam]}];        
	    Li=ListAllPartitions[gam-unit];
        Union[Map[Sort,
        Union[Flatten[
				Table[Union[Flatten[{{Flatten[{Li[[i]],{unit}},1]},
					    Table[
						  Table[If[j==k,Li[[i,j]]+unit,Li[[i,j]]]
						  ,{j,Length[Li[[i]]]}]
	                    ,{k,Length[Li[[i]]]}]}
                      ,1]]
				,{i,Length[Li]}],1]]
         ,1]]
	]
]];

ListAllPartitionsMult[gam_]:=Module[{Li},
  Li=ListAllPartitions[gam];
  Flatten[Table[ExpandPartitionMult[Tally[Li[[i]]]],{i,Length[Li]}],1]
];

ExpandPartitionMult[LiTally_]:=Module[{Nvec,Ntot,ListMult,ListDrop,ListExp},
  Nvec=First[LiTally][[1]];
  Ntot=LiTally[[1,2]];
  ListMult=Map[Flatten,ListAllPartitions[{Ntot}]]; 
  ListExp=Map[{Nvec,#}&,ListMult,{2}];   
  If[Length[LiTally]==1,ListExp,
    ListDrop=ExpandPartitionMult[Drop[LiTally,1]];
    Flatten[Table[Flatten[{ListExp[[i]],ListDrop[[j]]},1],{i,Length[ListExp]},{j,Length[ListDrop]}],1]
 ]
];

OmTToOmS[f_]:=f/.{OmT[gam_,y_]:>Module[{Li},
  Li=ListAllPartitionsMult[gam];
  OmS[gam,y]+Sum[If[Length[Li[[j]]]>2,
     CoulombH[Table[Li[[j,i,1]],{i,Length[Li[[j]]]}],Table[Li[[j,i,2]],{i,Length[Li[[j]]]}],y]
     Product[OmS[Li[[j,i,1]],y^Li[[j,i,2]]],{i,Length[Li[[j]]]}]
     ,0]
,{j,Length[Li]}]]
};

RandomFI[gam_]:=Module[{m,mnonzero,k,Cvec},
	m=Length[gam];
	mnonzero=Select[Range[m],gam[[#]]>0&];
      If[Length[mnonzero]==0,Cvec=0 Range[m],
        k=Last[mnonzero];
        Cvec=Table[Random[Integer,{-1000,1000}],{i,m}];
        Cvec[[k]]=-Sum[If[i==k,0,gam[[i]]Cvec[[i]]],{i,m}]/gam[[k]];
	];
	Cvec/$QuiverPerturb1
];

RandomCvec[gam_]:=RandomFI[gam];


HirzebruchR[J_,v_]:=1/((1-v)/(1-Exp[-(1-v)J])+v);

GrassmannianPoincare[k_,n_,y_]:=If[k<=n && n>=0,(-y)^(-k(n-k)) QFact[n,y]/QFact[k,y]/QFact[n-k,y],0];

AttractorFI[Mat_,Nvec_]:=-Table[Sum[Mat[[i,j]]Nvec[[j]],{j,Length[Mat]}],{i,Length[Mat]}];

FIFromZ[Nvec_,Zvec_]:=Module[{phi,Cvec},phi=Arg[Plus@@(Nvec Zvec)];
Cvec=Map[Rationalize[#,1/$QuiverPerturb1]&,Im[Exp[-I phi] Zvec]];
 Cvec -(Plus@@(Nvec Cvec))/(Plus@@Nvec)];

QuiverPlot[Mat_]:=GraphPlot[Table[Max[Mat[[i,j]],0],{i,Length[Mat]},{j,Length[Mat]}],
      DirectedEdges->True,MultiedgeStyle->True,VertexLabeling->True];

(* PlotQuiver[hMat_]:=
If[Depth[hMat]>2,GraphPlot[Flatten[Table[ConstantArray[i\[Rule]j,Length[hMat[[i,j]]]],{i,Length[hMat]},{j,Length[hMat]}]],DirectedEdges->True,MultiedgeStyle->True,VertexLabeling->True],GraphPlot[Table[Max[hMat[[i,j]],0],{i,Length[hMat]},{j,Length[hMat]}],
      DirectedEdges->True,MultiedgeStyle->True,VertexLabeling->True]]; *)
     
PlotQuiver[hMat_]:=Module[{Gr,V},
If[Depth[hMat[[1,1]]]>1,Gr=Flatten[Table[ConstantArray[i->j,Length[hMat[[i,j]]]],{i,Length[hMat]},{j,Length[hMat]}]],
Gr=Flatten[Table[ConstantArray[i->j,Max[hMat[[i,j]],0]],{i,Length[hMat]},{j,Length[hMat]}]]];
V=If[Length[$QuiverVertexLabels]==Length[hMat],$QuiverVertexLabels,Range[Length[hMat]]];
Graph[Gr,DirectedEdges->True,VertexLabels->Table[i->V[[i]],{i,Length[hMat]}]]];       

DisplayArrowMatrix[hMat_]:=MatrixForm[Map[Length, hMat, {2}]];

(* list loops and associated R-charges *)
ListLoopRCharges[Mat_,RMat_]:=Module[{perm},
perm=FindCycle[AdjacencyGraph[Table[If[Mat[[i,j]]>0,1,0],{i,Length[Mat]},{j,Length[Mat]}]],Infinity,All];
Table[{Table[perm[[i,j,1]],{j,Length[perm[[i]]]}],Plus@@Table[RMat[[perm[[i,j,1]],perm[[i,j,2]]]],{j,Length[perm[[i]]]}]},{i,Length[perm]}]
];

ThetaDerivativeAtZero[k_Integer] := ThetaDerivativeAtZero[k] =
  If[EvenQ[k], 0,
   Module[{w}, k! SeriesCoefficient[2 Pi Eta^3 w Exp[-Sum[Zeta[2 j]/j Eisenstein[2 j] w^(2 j), {j, 1, (k - 1)/2}]], {w, 0, k}]]];

ExpandTheta[f_]:=(f/.{Theta[x_]:>-I q^(1/8)(Exp[I Pi x]-Exp[-I Pi x])Product[(1-q^k)(1- q^k Exp[2Pi I x])(1-q^k Exp[-2Pi I x]),{k,1,$QuiverMaxPower}],
  Derivative[k_][Theta][x_]:>Module[{w},D[-I q^(1/8)(Exp[I Pi w]-Exp[-I Pi w])Product[(1-q^k)(1- q^k Exp[2Pi I w])(1-q^k Exp[-2Pi I w]),{k,1,$QuiverMaxPower}],{w,k}]/.w->x],
  Eisenstein[n_]:>1-2n/BernoulliB[n] Sum[DivisorSigma[n-1,m] q^m,{m,1,$QuiverMaxPower}]}/.Eta->q^(1/24)Product[1-q^k,{k,1,$QuiverMaxPower}]);

qSeries[f_]:=Series[f,{q,0,$QuiverMaxPower}];

UnitStepWarn[x_]:=Which[x>0,1,x<0,0,x==0,Print["UnitStepWarn: argument vanishes, returns 1/2"];1/2]; 

RandomDSZWithNoLoop[n_,$QuiverMaxPower_]:=Module[{Li,Mat},
Li={{1}};
While[Length[Li]>0,
Mat=Table[Random[Integer,{-$QuiverMaxPower,$QuiverMaxPower}],{i,n},{j,n}];
Mat=Mat-Transpose[Mat];
Li=ListLoopRCharges[Mat,0Mat];
];
Mat];
RandomDSZWithLoop[n_,$QuiverMaxPower_]:=Module[{Li,Mat},
Li={};
While[Length[Li]==0,
Mat=Table[Random[Integer,{-$QuiverMaxPower,$QuiverMaxPower}],{i,n},{j,n}];
Mat=Mat-Transpose[Mat];
Li=ListLoopRCharges[Mat,0Mat];
];
Mat];

TestMultipleBasisVector[Li_]:=And@@Map[Length[Cases[#,Except[0]]]==1&,Li,1];

DSZProd[Mat_,Nvec1_,Nvec2_]:=Sum[Mat[[i,j]]Nvec1[[i]]Nvec2[[j]],{i,Length[Nvec1]},{j,Length[Nvec2]}];

ResidueFast[f_,{x_,x0_}]:=SeriesCoefficient[Series[f,{x,x0,-1}],-1]/.SeriesCoefficient[0,-1]->0;

BinarySplits[Nvec_]:=Module[{Li,Li1,Nl},
If[Plus@@Nvec==1,Li1=Nvec,
Li=Drop[Drop[Flatten[Table[Table[Nl[i],{i,Length[Nvec]}],Evaluate[Sequence@@Table[{Nl[i],0,Nvec[[i]]},{i,Length[Nvec]}]]],Length[Nvec]-1],1],-1];
Li1=Take[Li,Ceiling[Length[Li]/2]];
Li1]];

ToPrimitive[Nvec_]:={Nvec/GCD@@Nvec,GCD@@Nvec};

ReduceDSZMatrix[Mat_,Li_]:=Module[{Mat2=Mat},
Do[
If[Li[[i,1]]==Li[[i,2]],
Do[Mat2[[Li[[i,1]],j]]:=0;
Mat2[[j,Li[[i,1]]]]:=0,{j,Length[Mat]}]
,Mat2[[Li[[i,1]],Li[[i,2]]]]:=0;
Mat2[[Li[[i,2]],Li[[i,1]]]]:=0;],{i,Length[Li]}];Mat2];

HeightMatrixToDSZ[hMat_]:=Table[Length[hMat[[i,j]]]-Length[hMat[[j,i]]],{i,Length[hMat]},{j,Length[hMat]}];

HeightMatrixFromPotential[Wp_,Wm_,ijk1_,ijk2_]:=Module[{WL,Li,Mat,EqW,EqV,so,i1,j1,k1,i2,j2,k2,NumberVertices},
If[Length[ijk1]==3,{i1,j1,k1}=ijk1,If[Length[ijk1]==2,{i1,j1}=ijk1;k1=1,Message[HeightMatrixFromPotential::arrowIndices]]];
If[Length[ijk2]==3,{i2,j2,k2}=ijk2,If[Length[ijk2]==2,{i2,j2}=ijk2;k2=1,Message[HeightMatrixFromPotential::arrowIndices]]];
WL=List@@Expand[Wp+Wm]; 
If[Length[Cases[WL,_Times]]>0,Message[Potential::sign]];
If[Length[Cases[WL,_Integer]]>0,Message[Potential::duplicate]];
Li=Union[Flatten[Table[List@@WL[[i]],{i,Length[WL]}]]]/.Phi[x__]:>{x};
NumberVertices=Max[Li[[All,1;;2]]];
Mat=Table[Count[Li,{i,j,k_}],{i,NumberVertices},{j,NumberVertices}];
EqW=Table[Plus@@List@@WL[[i]]==h3,{i,Length[WL]}];
(* vertex constraint *)
EqV=Table[Sum[Sum[Phi[i,j,k],{k,Mat[[i,j]]}]-Sum[Phi[j,i,k],{k,Mat[[j,i]]}],{j,NumberVertices}]==0,{i,NumberVertices}];
so=Solve[Flatten[{EqW,EqV,Phi[i1,j1,k1]==h1,Phi[i2,j2,k2]==h2}]][[1]];
Table[Table[Phi[i,j,k],{k,Mat[[i,j]]}],{i,NumberVertices},{j,NumberVertices}]/.so];

QuiverMultiplierMat[i_,j_]:=If[Depth[$QuiverMultiplier]==1,$QuiverMultiplier,$QuiverMultiplier[[i,j]]];



CyclicQuiverDSZ[Li_]:=Map[RotateRight,DiagonalMatrix[Li]]-Transpose[Map[RotateRight,DiagonalMatrix[Li]]];

(* CyclicQuiverOmS[avec_,t_]:=Module[{n,P,eps,Pexp,x},n=Length[avec]; P=-1/2(t-1/t)/(1/t Product[(1+x[i] t),{i,n}]-t Product[(1+x[i] /t),{i,n}])(t Product[x[i]/(1+x[i] t),{i,n}]+1/t Product[x[i]/(1+x[i]/ t),{i,n}])+ 1/2Sum[(1-x[k]^2)/(1+x[k] t)/(1+x[k]/t)Product[If[i==k,1,x[i]/(1-x[i]/x[k])/(1-x[i]x[k])],{i,n}],{k,n}];
  Pexp=SeriesCoefficient[Series[P/.x[i_]->eps x[i],{eps,0,Plus@@avec}],Plus@@avec];
PrintTemporary["Simplifying"];
Pexp=Simplify[Pexp];
 Do[PrintTemporary["Taking derivative ",i];Pexp=D[Pexp,{x[i],avec[[i]]}]/avec[[i]]!/.x[i]->0,{i,n}];Simplify[Pexp]];

CyclicQuiverOmAtt[avec_,y_]:=Module[{n,P,eps,Pexp,x,avec2},
n=Length[avec]; 
avec2=Sort[avec];
P=Product[x[i] /(1+y x[i])/(1+x[i]/y),{i,n-1}](1/y Product[(1+y x[i]),{i,n-1}]-y  Product[(1+x[i]/y),{i,n-1}])/(1/y Product[(1+y x[i]),{i,n}]-y  Product[(1+x[i]/y),{i,n}]);
  Pexp=SeriesCoefficient[Series[P/.x[i_]->eps x[i],{eps,0,Plus@@avec}],Plus@@avec];
PrintTemporary["Simplifying"];
Pexp=Simplify[Pexp];
 Do[PrintTemporary["Taking derivative ",i];Pexp=D[Pexp,{x[i],avec[[i]]}]/avec[[i]]!/.x[i]->0,{i,n}];Simplify[Pexp]];

CyclicQuiverTrivialStacky[avec_,y_]:=Module[{n,P,eps,Pexp,x},
n=Length[avec]; 
P=Product[x[i] /(1-y x[i]),{i,n}](y^n/(y-1/y)^n+y /(1/y Product[(1-y x[i]),{i,n}]-y  Product[(1-x[i]/y),{i,n}]));
  Pexp=SeriesCoefficient[Series[P/.x[i_]->eps x[i],{eps,0,Plus@@avec}],Plus@@avec];
PrintTemporary["Simplifying"];
Pexp=Simplify[Pexp];
 Do[PrintTemporary["Taking derivative ",i];Pexp=D[Pexp,{x[i],avec[[i]]}]/avec[[i]]!/.x[i]->0,{i,n}];Simplify[Pexp]];

DerangementIndex[avec_,y_]:=Module[{n,P,eps,Pexp,x},
n=Length[avec]; P=1/((1/y Product[(1-y x[i]),{i,n}]-y  Product[(1-x[i]/y),{i,n}])/(1/y-y));
  Pexp=SeriesCoefficient[Series[P/.x[i_]->eps x[i],{eps,0,Plus@@avec}],Plus@@avec];
PrintTemporary["Simplifying"];
Pexp=Simplify[Pexp];
 Do[PrintTemporary["Taking derivative ",i];Pexp=D[Pexp,{x[i],avec[[i]]}]/avec[[i]]!/.x[i]->0,{i,n}];Simplify[Pexp]];

*)

CyclicQuiverOmS[avec_,t_]:=Module[{n,P},n=Length[avec]; P=-1/2(t-1/t)/(1/t Product[(1+x[i] t),{i,n}]-t Product[(1+x[i] /t),{i,n}])(t Product[x[i]/(1+x[i] t),{i,n}]+1/t Product[x[i]/(1+x[i]/ t),{i,n}])+ 1/2Sum[(1-x[k]^2)/(1+x[k] t)/(1+x[k]/t)Product[If[i==k,1,x[i]/(1-x[i]/x[k])/(1-x[i]x[k])],{i,n}],{k,n}];
SeriesCoefficient[P,##]&@@Table[{x[i],0,avec[[i]]},{i,n}]
];

CyclicQuiverOmAtt[avec_,y_]:=Module[{n,P,avec2},
n=Length[avec]; 
avec2=Sort[avec];
P=Product[x[i] /(1+y x[i])/(1+x[i]/y),{i,n-1}](1/y Product[(1+y x[i]),{i,n-1}]-y  Product[(1+x[i]/y),{i,n-1}])/(1/y Product[(1+y x[i]),{i,n}]-y  Product[(1+x[i]/y),{i,n}]);
 SeriesCoefficient[P,##]&@@Table[{x[i],0,avec[[i]]},{i,n}]];

CyclicQuiverTrivialStacky[avec_,y_]:=Module[{n,P,eps,Pexp,x},
n=Length[avec]; 
P=Product[x[i] /(1-y x[i]),{i,n}](y^n/(y-1/y)^n+y /(1/y Product[(1-y x[i]),{i,n}]-y  Product[(1-x[i]/y),{i,n}]));
 SeriesCoefficient[P,##]&@@Table[{x[i],0,avec[[i]]},{i,n}]];


CyclicQuiverOmAttUnrefined[avec_]:=
(-1)^(1+Plus@@avec)((Times@@avec)/Max[avec]-
Integrate[Product[LaguerreL[avec[[i]]-1,1,s],{i,Length[avec]}]Exp[-s],{s,0,Infinity}]);
  
DerangementIndex[avec_,y_]:=Module[{n,P},
n=Length[avec]; P=1/((1/y Product[(1-y x[i]),{i,n}]-y  Product[(1-x[i]/y),{i,n}])/(1/y-y));
 SeriesCoefficient[P,##]&@@Table[{x[i],0,avec[[i]]},{i,n}]]; 
 
  



(* ::Subsection:: *)
(*Data for common brane tilings*)


ListKnownBraneTilings:=Do[Print[i,":",BraneTilingsData[[i,1]]];,{i,Length[BraneTilingsData]}];
BraneTilingsData={
{"C^3",{{0,0},{0,1},{1,0}},{{{h1+h3/3,h2+h3/3,-h1-h2+h3/3}}},Phi[1,1,1]**Phi[1,1,2]**Phi[1,1,3],Phi[1,1,1]**Phi[1,1,3]**Phi[1,1,2],{-(1/2),Sqrt[3]/2},{1,0}},
{"Conifold=Y10",{{0,0},{0,1},{1,1},{1,0},{0,0},{1,1}},{{{},{h1+h3/4,-h1+h3/4}},{{h2+h3/4,-h2+h3/4},{}}},Phi[1,2,1]**Phi[2,1,1]**Phi[1,2,2]**Phi[2,1,2],Phi[1,2,1]**Phi[2,1,2]**Phi[1,2,2]**Phi[2,1,1],{-(1/2),Sqrt[3]/2},{1,0}},
{"C^2xC/2",{{0,1},{0,0},{1,0},{2,0},{0,1},{1,0}},{{{h1},{h2,-h1-h2+h3}},{{h2,-h1-h2+h3},{h1}}},Phi[1,1,1]**Phi[1,2,2]**Phi[2,1,1]+Phi[1,1,1]**Phi[1,2,1]**Phi[2,1,2],Phi[1,2,2]**Phi[2,1,1]**Phi[2,2,1]+Phi[1,2,1]**Phi[2,1,2]**Phi[2,2,1],{-(1/2),Sqrt[3]/2},{1,0}},
{"C^2xC/3",{{0,1},{0,0},{1,0},{2,0},{3,0},{0,1},{1,0},{2,0},{0,1}},{{{h1},{h2},{-h1-h2+h3}},{{-h1-h2+h3},{h1},{h2}},{{h2},{-h1-h2+h3},{h1}}},Phi[1,1,1]**Phi[1,2,1]**Phi[2,1,1]+Phi[2,2,1]**Phi[2,3,1]**Phi[3,2,1]+Phi[1,3,1]**Phi[3,1,1]**Phi[3,3,1],Phi[1,2,1]**Phi[2,1,1]**Phi[2,2,1]+Phi[1,1,1]**Phi[1,3,1]**Phi[3,1,1]+Phi[2,3,1]**Phi[3,2,1]**Phi[3,3,1],{-(1/2),Sqrt[3]/2},{1,0}},
{"C^3/2x2",{{0,0},{2,0},{0,2},{0,1},{1,0},{1,1},{0,1}},{{{},{h1},{h2},{-h1-h2+h3}},{{h1},{},{-h1-h2+h3},{h2}},{{h2},{-h1-h2+h3},{},{h1}},{{-h1-h2+h3},{h2},{h1},{}}},Phi[1,3,1]**Phi[2,1,1]**Phi[3,2,1]+Phi[1,2,1]**Phi[2,4,1]**Phi[4,1,1]+Phi[2,3,1]**Phi[3,4,1]**Phi[4,2,1]+Phi[1,4,1]**Phi[3,1,1]**Phi[4,3,1],Phi[1,2,1]**Phi[2,3,1]**Phi[3,1,1]+Phi[1,3,1]**Phi[3,4,1]**Phi[4,1,1]+Phi[1,4,1]**Phi[2,1,1]**Phi[4,2,1]+Phi[2,4,1]**Phi[3,2,1]**Phi[4,3,1],{-(1/2),Sqrt[3]/2},{1,0}},
{"SPP=L121",{{0,0},{2,0},{1,1},{0,1},{0,0},{1,1},{1,0}},{{{-h1-h2+h3},{h1},{h2}},{{h2},{},{-h2+h3/2}},{{h1},{-h1+h3/2},{}}},Phi[1,1,1]**Phi[1,3,1]**Phi[3,1,1]+Phi[1,2,1]**Phi[2,1,1]**Phi[2,3,1]**Phi[3,2,1],Phi[1,1,1]**Phi[1,2,1]**Phi[2,1,1]+Phi[1,3,1]**Phi[2,3,1]**Phi[3,1,1]**Phi[3,2,1],{0,1},{1,0}},
{"L131",{{0,0},{1,-1},{1,0},{1,1},{1,2},{0,1}},{{{h2},{h1},{},{-h1-h2+h3}},{{-h1-h2+h3},{h2},{h1},{}},{{},{-h1-h2+h3},{},{h1+h2-h3/2}},{{h1},{},{-h1+h3/2},{}}},Phi[1,1,1]**Phi[1,2,1]**Phi[2,1,1]+Phi[2,2,1]**Phi[2,3,1]**Phi[3,2,1]+Phi[1,4,1]**Phi[3,4,1]**Phi[4,1,1]**Phi[4,3,1],Phi[1,2,1]**Phi[2,1,1]**Phi[2,2,1]+Phi[1,1,1]**Phi[1,4,1]**Phi[4,1,1]+Phi[2,3,1]**Phi[3,2,1]**Phi[3,4,1]**Phi[4,3,1],{-(1/2),Sqrt[3]/2},{1,0}},
{"P2=C^3/(1,1,1)",{{0,0},{1,0},{0,1},{-1,-1},{1,0},{0,1},{0,0},{-1,-1}},{{{},{h1,h2,-h1-h2+h3},{}},{{},{},{h1,h2,-h1-h2+h3}},{{h1,h2,-h1-h2+h3},{},{}}},Phi[1,2,2]**Phi[2,3,3]**Phi[3,1,1]+Phi[1,2,3]**Phi[2,3,1]**Phi[3,1,2]+Phi[1,2,1]**Phi[2,3,2]**Phi[3,1,3],Phi[1,2,3]**Phi[2,3,2]**Phi[3,1,1]+Phi[1,2,1]**Phi[2,3,3]**Phi[3,1,2]+Phi[1,2,2]**Phi[2,3,1]**Phi[3,1,3],{-(1/2),Sqrt[3]/2},{1,0}},
{"F0.1=P1xP1",{{1,0},{0,1},{-1,0},{0,-1},{1,0},{-1,0},{0,1},{0,-1}},{{{},{h1,-h1+(2 h3)/3},{h2,-h2+(2 h3)/3},{}},{{},{},{},{h2,-h2+(2 h3)/3}},{{},{},{},{h1,-h1+(2 h3)/3}},{{h1+h2-h3/3,h1-h2+h3/3,-h1+h2+h3/3,-h1-h2+h3},{},{},{}}},Phi[1,2,2]**Phi[2,4,2]**Phi[4,1,1]+Phi[1,3,1]**Phi[3,4,2]**Phi[4,1,2]+Phi[1,3,2]**Phi[3,4,1]**Phi[4,1,3]+Phi[1,2,1]**Phi[2,4,1]**Phi[4,1,4],Phi[1,3,2]**Phi[3,4,2]**Phi[4,1,1]+Phi[1,2,2]**Phi[2,4,1]**Phi[4,1,2]+Phi[1,2,1]**Phi[2,4,2]**Phi[4,1,3]+Phi[1,3,1]**Phi[3,4,1]**Phi[4,1,4],{-(1/2),Sqrt[3]/2},{1,0}},
{"F0.2=P1xP1",{{1,0},{0,1},{-1,0},{0,-1},{1,0},{-1,0},{0,1},{0,-1}},{{{},{h1,-h1+h3/2},{},{}},{{},{},{h2,-h2+h3/2},{}},{{},{},{},{h1,-h1+h3/2}},{{h2,-h2+h3/2},{},{},{}}},Phi[1,2,1]**Phi[2,3,2]**Phi[3,4,2]**Phi[4,1,1]+Phi[1,2,1]**Phi[2,3,1]**Phi[3,4,2]**Phi[4,1,2],Phi[1,2,2]**Phi[2,3,2]**Phi[3,4,1]**Phi[4,1,1]+Phi[1,2,2]**Phi[2,3,1]**Phi[3,4,1]**Phi[4,1,2],{-(1/2),Sqrt[3]/2},{1,0}},
{"F1=dP1=Y21=L312",{{1,0},{0,1},{-1,1},{0,-1},{1,0}},{{{},{h1},{-((2 h1)/3)+h3/2},{}},{{},{},{h2,h1/3-h2+h3/2},{}},{{},{},{},{h1/3+h2,-((4 h1)/3)+h3/2,(2 h1)/3-h2+h3/2}},{{h2,h1/3-h2+h3/2},{-((2 h1)/3)+h3/2},{},{}}},Phi[1,2,1]**Phi[2,3,2]**Phi[3,4,2]**Phi[4,1,1]+Phi[1,3,1]**Phi[3,4,1]**Phi[4,1,2]+Phi[2,3,1]**Phi[3,4,3]**Phi[4,2,1],Phi[1,3,1]**Phi[3,4,3]**Phi[4,1,1]+Phi[1,2,1]**Phi[2,3,1]**Phi[3,4,2]**Phi[4,1,2]+Phi[2,3,2]**Phi[3,4,1]**Phi[4,2,1],{0,1},{1,0.2}},
{"F2=C^3/(1,1,2)",{{1,0},{0,1},{-1,2},{0,-1},{1,0}},{{{},{h1,h2},{-h1-h2+h3},{}},{{},{},{h1,h2},{-h1-h2+h3}},{{-h1-h2+h3},{},{},{h1,h2}},{{h1,h2},{-h1-h2+h3},{},{}}},Phi[1,2,1]**Phi[2,3,2]**Phi[3,1,1]+Phi[1,2,2]**Phi[2,4,1]**Phi[4,1,1]+Phi[1,3,1]**Phi[3,4,1]**Phi[4,1,2]+Phi[2,3,1]**Phi[3,4,2]**Phi[4,2,1],Phi[1,2,2]**Phi[2,3,1]**Phi[3,1,1]+Phi[1,3,1]**Phi[3,4,2]**Phi[4,1,1]+Phi[1,2,1]**Phi[2,4,1]**Phi[4,1,2]+Phi[2,3,2]**Phi[3,4,1]**Phi[4,2,1],{-(1/2),Sqrt[3]/2},{1,0}},
{"dP2.1",{{1,0},{0,1},{-1,0},{-1,-1},{0,-1}},{{{},{h1},{h2},{},{}},{{},{},{},{2 h1+3 h2-h3,-((8 h1)/3)-(11 h2)/3+2 h3},{}},{{},{},{},{3 h1+2 h2-h3,-((11 h1)/3)-(8 h2)/3+2 h3},{}},{{-3 h1-3 h2+2 h3},{},{},{},{-(h1/3)-(7 h2)/3+h3,-((7 h1)/3)-h2/3+h3,(13 h1)/3+(13 h2)/3-2 h3}},{{4 h1+4 h2-2 h3},{-((5 h1)/3)-(2 h2)/3+h3},{-((2 h1)/3)-(5 h2)/3+h3},{},{}}},Phi[1,3,1]**Phi[3,4,1]**Phi[4,1,1]+Phi[1,2,1]**Phi[2,4,2]**Phi[4,5,2]**Phi[5,1,1]+Phi[2,4,1]**Phi[4,5,1]**Phi[5,2,1]+Phi[3,4,2]**Phi[4,5,3]**Phi[5,3,1],Phi[1,2,1]**Phi[2,4,1]**Phi[4,1,1]+Phi[1,3,1]**Phi[3,4,2]**Phi[4,5,1]**Phi[5,1,1]+Phi[2,4,2]**Phi[4,5,3]**Phi[5,2,1]+Phi[3,4,1]**Phi[4,5,2]**Phi[5,3,1],{-(1/3),1},{1,0}},
{"dP2.2",{{1,0},{0,1},{-1,0},{-1,-1},{0,-1}},{{{},{h1,h2},{},{},{}},{{},{},{-2 h1-3 h2+(3 h3)/2,h1+2 h2-h3/2},{(4 h1)/5+(2 h2)/5+h3/10},{}},{{},{},{},{-((6 h1)/5)-(3 h2)/5+(3 h3)/5},{h1/5-(2 h2)/5+(2 h3)/5}},{{-((4 h1)/5)-(7 h2)/5+(9 h3)/10},{},{},{},{(2 h1)/5+(6 h2)/5-h3/5}},{{(9 h1)/5+(12 h2)/5-(9 h3)/10},{-((6 h1)/5)-(8 h2)/5+(11 h3)/10},{},{},{}}},Phi[1,2,1]**Phi[2,3,2]**Phi[3,4,1]**Phi[4,1,1]+Phi[1,2,2]**Phi[2,3,1]**Phi[3,5,1]**Phi[5,1,1]+Phi[2,4,1]**Phi[4,5,1]**Phi[5,2,1],Phi[1,2,2]**Phi[2,4,1]**Phi[4,1,1]+Phi[1,2,1]**Phi[2,3,1]**Phi[3,4,1]**Phi[4,5,1]**Phi[5,1,1]+Phi[2,3,2]**Phi[3,5,1]**Phi[5,2,1],{0,1},{3/2,-(1/3)}},
{"dP3.1",{{1,0},{1,1},{0,1},{-1,0},{-1,-1},{0,-1}},{{{},{h1},{h2},{},{},{}},{{},{},{-h1-3 h2+(4 h3)/3},{h1+2 h2-h3/2},{},{}},{{},{},{},{-2 h1-3 h2+(3 h3)/2},{h1+h2-h3/6},{}},{{},{},{},{},{-h1+h3/3},{-h2+(2 h3)/3}},{{-h1-2 h2+(7 h3)/6},{},{},{},{},{h1+3 h2-h3}},{{2 h1+3 h2-(7 h3)/6},{-h1-h2+(5 h3)/6},{},{},{},{}}},Phi[1,3,1]**Phi[3,5,1]**Phi[5,1,1]+Phi[1,2,1]**Phi[2,3,1]**Phi[3,4,1]**Phi[4,5,1]**Phi[5,6,1]**Phi[6,1,1]+Phi[2,4,1]**Phi[4,6,1]**Phi[6,2,1],Phi[1,2,1]**Phi[2,4,1]**Phi[4,5,1]**Phi[5,1,1]+Phi[1,3,1]**Phi[3,4,1]**Phi[4,6,1]**Phi[6,1,1]+Phi[2,3,1]**Phi[3,5,1]**Phi[5,6,1]**Phi[6,2,1],{-(1/2),Sqrt[3]/2},{1,0}},
{"dP3.2",{{1,0},{1,1},{0,1},{-1,0},{-1,-1},{0,-1}},{{{},{h1,-h1+h3/2},{h2},{},{},{}},{{},{},{-2 h2+(7 h3)/8},{h1/2+h2/2+h3/16},{-(h1/2)+h2/2+(5 h3)/16},{}},{{},{},{},{-(h1/2)-h2/2+(9 h3)/16},{h1/2-h2/2+(5 h3)/16},{}},{{h1/2-h2/2+(7 h3)/16},{},{},{},{},{-(h1/2)+h2/2+(3 h3)/16}},{{-(h1/2)-h2/2+(11 h3)/16},{},{},{},{},{h1/2+h2/2-h3/16}},{{2 h2-(5 h3)/8},{-h2+(3 h3)/4},{},{},{},{}}},Phi[1,2,2]**Phi[2,4,1]**Phi[4,1,1]+Phi[1,3,1]**Phi[3,5,1]**Phi[5,1,1]+Phi[1,2,1]**Phi[2,3,1]**Phi[3,4,1]**Phi[4,6,1]**Phi[6,1,1]+Phi[2,5,1]**Phi[5,6,1]**Phi[6,2,1],Phi[1,3,1]**Phi[3,4,1]**Phi[4,1,1]+Phi[1,2,1]**Phi[2,5,1]**Phi[5,1,1]+Phi[1,2,2]**Phi[2,3,1]**Phi[3,5,1]**Phi[5,6,1]**Phi[6,1,1]+Phi[2,4,1]**Phi[4,6,1]**Phi[6,2,1],{0,3/2},{1,0}},
{"dP3.3",{{1,0},{1,1},{0,1},{-1,0},{-1,-1},{0,-1}},{{{},{h1,-h1+(2 h3)/5},{h2},{-h2+(4 h3)/5},{},{}},{{},{},{-h2+(3 h3)/5},{h2-h3/5},{},{}},{{},{},{},{},{-(h1/2)+(2 h3)/5},{h1/2+h3/5}},{{},{},{},{},{h1/2+h3/5},{-(h1/2)+(2 h3)/5}},{{h1/2-h2+(3 h3)/5,-(h1/2)+h2},{},{},{},{},{}},{{-(h1/2)-h2+(4 h3)/5,h1/2+h2-h3/5},{},{},{},{},{}}},Phi[1,3,1]**Phi[3,5,1]**Phi[5,1,1]+Phi[1,2,2]**Phi[2,4,1]**Phi[4,5,1]**Phi[5,1,1]+Phi[1,2,2]**Phi[2,3,1]**Phi[3,6,1]**Phi[6,1,2]+Phi[1,4,1]**Phi[4,6,1]**Phi[6,1,2],Phi[1,2,1]**Phi[2,3,1]**Phi[3,5,1]**Phi[5,1,2]+Phi[1,4,1]**Phi[4,5,1]**Phi[5,1,2]+Phi[1,3,1]**Phi[3,6,1]**Phi[6,1,1]+Phi[1,2,1]**Phi[2,4,1]**Phi[4,6,1]**Phi[6,1,1],{0,2},{1,0}},
{"dP3.4",{{1,0},{1,1},{0,1},{-1,0},{-1,-1},{0,-1}},{{{},{h1,h2,-h1-h2+h3},{-h1+(2 h3)/3,-h2+(2 h3)/3,h1+h2-h3/3},{},{},{}},{{},{},{},{-(h1/2)-h2/2+(2 h3)/3},{h2/2+h3/6},{h1/2+h3/6}},{{},{},{},{h1/2+h2/2},{-(h2/2)+h3/2},{-(h1/2)+h3/2}},{{-(h1/2)+h2/2+h3/3,h1/2-h2/2+h3/3},{},{},{},{},{}},{{h1+h2/2-h3/6,-h1-h2/2+(5 h3)/6},{},{},{},{},{}},{{-(h1/2)-h2+(5 h3)/6,h1/2+h2-h3/6},{},{},{},{},{}}},Phi[1,2,1]**Phi[2,4,1]**Phi[4,1,1]+Phi[1,3,1]**Phi[3,4,1]**Phi[4,1,2]+Phi[1,2,3]**Phi[2,5,1]**Phi[5,1,1]+Phi[1,3,3]**Phi[3,5,1]**Phi[5,1,2]+Phi[1,2,2]**Phi[2,6,1]**Phi[6,1,1]+Phi[1,3,2]**Phi[3,6,1]**Phi[6,1,2],Phi[1,3,2]**Phi[3,4,1]**Phi[4,1,1]+Phi[1,2,2]**Phi[2,4,1]**Phi[4,1,2]+Phi[1,3,1]**Phi[3,5,1]**Phi[5,1,1]+Phi[1,2,1]**Phi[2,5,1]**Phi[5,1,2]+Phi[1,3,3]**Phi[3,6,1]**Phi[6,1,1]+Phi[1,2,3]**Phi[2,6,1]**Phi[6,1,2],{-(1/2),Sqrt[3]/2},{1,0}},
{"PdP2",{{1,0},{-1,1},{-1,0},{-1,-1},{0,-1}},{{{},{h1,h2},{-h1-h2+h3},{},{}},{{},{},{h1,h2},{-((3 h1)/5)-h2+(4 h3)/5},{}},{{-h1-h2+h3},{},{},{(2 h1)/5+h2-h3/5},{(3 h1)/5+h3/5}},{{(3 h1)/5+h3/5},{},{},{},{-((4 h1)/5)+(2 h3)/5}},{{(2 h1)/5+h2-h3/5},{-((3 h1)/5)-h2+(4 h3)/5},{},{},{}}},Phi[1,2,2]**Phi[2,3,1]**Phi[3,1,1]+Phi[1,3,1]**Phi[3,4,1]**Phi[4,1,1]+Phi[1,3,1]**Phi[3,5,1]**Phi[5,1,1]+Phi[2,3,1]**Phi[3,4,1]**Phi[4,5,1]**Phi[5,2,1],Phi[1,2,1]**Phi[2,3,2]**Phi[3,1,1]+Phi[1,2,2]**Phi[2,4,1]**Phi[4,1,1]+Phi[1,2,1]**Phi[2,4,1]**Phi[4,5,1]**Phi[5,1,1]+Phi[2,3,2]**Phi[3,5,1]**Phi[5,2,1],{-(1/2),Sqrt[3]/2},{1,0}},
{"PdP3a=C^3/(1,2,3)",{{-1,0},{0,-1},{2,3}},{{{},{h1},{h2},{-h1-h2+h3},{},{}},{{},{},{h1},{h2},{-h1-h2+h3},{}},{{},{},{},{h1},{h2},{-h1-h2+h3}},{{-h1-h2+h3},{},{},{},{h1},{h2}},{{h2},{-h1-h2+h3},{},{},{},{h1}},{{h1},{h2},{-h1-h2+h3},{},{},{}}},Phi[1,2,1]**Phi[2,4,1]**Phi[4,1,1]+Phi[1,4,1]**Phi[4,5,1]**Phi[5,1,1]+Phi[2,3,1]**Phi[3,5,1]**Phi[5,2,1]+Phi[1,3,1]**Phi[3,6,1]**Phi[6,1,1]+Phi[2,5,1]**Phi[5,6,1]**Phi[6,2,1]+Phi[3,4,1]**Phi[4,6,1]**Phi[6,3,1],Phi[1,3,1]**Phi[3,4,1]**Phi[4,1,1]+Phi[1,2,1]**Phi[2,5,1]**Phi[5,1,1]+Phi[2,4,1]**Phi[4,5,1]**Phi[5,2,1]+Phi[1,4,1]**Phi[4,6,1]**Phi[6,1,1]+Phi[2,3,1]**Phi[3,6,1]**Phi[6,2,1]+Phi[3,5,1]**Phi[5,6,1]**Phi[6,3,1],{-(1/2),Sqrt[3]/2},{1,0}},
{"PdP3b",{{1,0},{0,1},{-1,1},{-1,0},{-1,-1},{0,-1}},{{{},{h1},{h2},{-h1-h2+h3},{},{}},{{h1},{},{},{},{h1/3+h2},{-((4 h1)/3)-h2+h3}},{{},{-h1-h2+h3},{},{(5 h1)/3+2 h2-h3},{},{}},{{},{h2},{},{},{},{(2 h1)/3}},{{-((4 h1)/3)-h2+h3},{},{(2 h1)/3},{},{},{}},{{h1/3+h2},{},{},{},{-h1-2 h2+h3},{}}},Phi[1,4,1]**Phi[2,1,1]**Phi[4,2,1]+Phi[2,5,1]**Phi[3,2,1]**Phi[5,3,1]+Phi[1,2,1]**Phi[2,6,1]**Phi[6,1,1]+Phi[1,3,1]**Phi[3,4,1]**Phi[4,6,1]**Phi[5,1,1]**Phi[6,5,1],Phi[1,3,1]**Phi[2,1,1]**Phi[3,2,1]+Phi[1,2,1]**Phi[2,5,1]**Phi[5,1,1]+Phi[1,4,1]**Phi[4,6,1]**Phi[6,1,1]+Phi[2,6,1]**Phi[3,4,1]**Phi[4,2,1]**Phi[5,3,1]**Phi[6,5,1],{-(1/2),Sqrt[3]/2},{1,0}},
{"PdP3c=SPP/2",{{1,0},{0,1},{-1,2},{-1,1},{-1,0},{0,-1}},{{{},{},{h1},{},{},{-h1+h3/2}},{{h2},{},{},{},{-h2+h3/2},{}},{{},{},{},{h2},{},{-h2+h3/2}},{{},{h1},{},{},{-h1+h3/2},{}},{{-h2+h3/2},{},{-h1+h3/2},{},{},{h1+h2}},{{},{-h1+h3/2},{},{-h2+h3/2},{h1+h2},{}}},Phi[1,3,1]**Phi[3,4,1]**Phi[4,5,1]**Phi[5,1,1]+Phi[2,5,1]**Phi[5,6,1]**Phi[6,2,1]+Phi[1,6,1]**Phi[2,1,1]**Phi[4,2,1]**Phi[6,4,1]+Phi[3,6,1]**Phi[5,3,1]**Phi[6,5,1],Phi[2,5,1]**Phi[3,4,1]**Phi[4,2,1]**Phi[5,3,1]+Phi[1,3,1]**Phi[2,1,1]**Phi[3,6,1]**Phi[6,2,1]+Phi[4,5,1]**Phi[5,6,1]**Phi[6,4,1]+Phi[1,6,1]**Phi[5,1,1]**Phi[6,5,1],{-(1/2),Sqrt[3]/2},{1,0}},
{"PdP4a",{{1,0},{0,1},{-1,2},{-1,1},{-1,0},{0,-1},{1,-1}},{{{},{},{h2},{},{},{h1},{}},{{},{},{(35 h1)/4+(39 h2)/4-(23 h3)/4},{},{},{-((31 h1)/4)-(35 h2)/4+(23 h3)/4},{}},{{},{},{},{(5 h1)/2+(9 h2)/2-2 h3,-12 h1-16 h2+(19 h3)/2},{},{},{11 h1+13 h2-(15 h3)/2}},{{12 h1+15 h2-(17 h3)/2},{-((45 h1)/4)-(57 h2)/4+(35 h3)/4},{},{},{(19 h1)/4+(19 h2)/4-(11 h3)/4},{},{-9 h1-9 h2+6 h3}},{{},{},{-((29 h1)/4)-(37 h2)/4+(23 h3)/4},{},{},{(33 h1)/4+(41 h2)/4-(23 h3)/4},{}},{{},{},{},{19 h1+23 h2-(27 h3)/2,-13 h1-15 h2+(19 h3)/2},{},{},{-((9 h1)/2)-(13 h2)/2+4 h3}},{{-11 h1-14 h2+(17 h3)/2},{(49 h1)/4+(61 h2)/4-(35 h3)/4},{},{},{-((15 h1)/4)-(15 h2)/4+(11 h3)/4},{},{}}},Phi[1,3,1]**Phi[3,4,2]**Phi[4,1,1]+Phi[2,3,1]**Phi[3,4,1]**Phi[4,2,1]+Phi[4,5,1]**Phi[5,6,1]**Phi[6,4,2]+Phi[1,6,1]**Phi[4,7,1]**Phi[6,4,1]**Phi[7,1,1]+Phi[2,6,1]**Phi[6,7,1]**Phi[7,2,1]+Phi[3,7,1]**Phi[5,3,1]**Phi[7,5,1],Phi[3,4,1]**Phi[4,5,1]**Phi[5,3,1]+Phi[2,6,1]**Phi[4,2,1]**Phi[6,4,1]+Phi[1,6,1]**Phi[4,1,1]**Phi[6,4,2]+Phi[1,3,1]**Phi[3,7,1]**Phi[7,1,1]+Phi[2,3,1]**Phi[3,4,2]**Phi[4,7,1]**Phi[7,2,1]+Phi[5,6,1]**Phi[6,7,1]**Phi[7,5,1],{0,2},{1,-1}},
{"PdP4b",{{1,0},{0,1},{-1,2},{-1,1},{-1,0},{-1,-1},{0,-1}},{{{},{},{h2},{},{},{h1},{-((3 h1)/4)-h2+(7 h3)/8}},{{-(h1/4)+h2+h3/8},{},{},{},{(5 h1)/4-h3/8},{-((3 h1)/4)-h2+(7 h3)/8},{}},{{},{},{},{-h1+h3/2},{},{},{(3 h1)/4+h3/8}},{{},{h2},{},{},{-(h1/4)-h2+(5 h3)/8},{},{}},{{(5 h1)/4-h3/8},{},{-(h1/4)-h2+(5 h3)/8},{},{},{-(h1/2)+h2+h3/4},{}},{{},{-((3 h1)/4)-h2+(7 h3)/8},{},{(3 h1)/4+h3/8},{},{},{-(h1/4)+h2+h3/8}},{{-((3 h1)/4)-h2+(7 h3)/8},{h1},{},{},{-(h1/2)+h2+h3/4},{},{}}},Phi[1,3,1]**Phi[3,4,1]**Phi[4,5,1]**Phi[5,1,1]+Phi[2,5,1]**Phi[5,6,1]**Phi[6,2,1]+Phi[2,6,1]**Phi[4,2,1]**Phi[6,4,1]+Phi[1,6,1]**Phi[6,7,1]**Phi[7,1,1]+Phi[1,7,1]**Phi[2,1,1]**Phi[7,2,1]+Phi[3,7,1]**Phi[5,3,1]**Phi[7,5,1],Phi[2,5,1]**Phi[3,4,1]**Phi[4,2,1]**Phi[5,3,1]+Phi[1,6,1]**Phi[2,1,1]**Phi[6,2,1]+Phi[4,5,1]**Phi[5,6,1]**Phi[6,4,1]+Phi[1,3,1]**Phi[3,7,1]**Phi[7,1,1]+Phi[2,6,1]**Phi[6,7,1]**Phi[7,2,1]+Phi[1,7,1]**Phi[5,1,1]**Phi[7,5,1],{0,1},{1,0}},
{"PdP5a=Conifold/2x2",{{1,0},{1,1},{0,1},{-1,1},{-1,0},{-1,-1},{0,-1},{1,-1}},{{{},{},{h1},{-h1+h3/2},{},{},{},{}},{{},{},{-h1+h3/2},{h1},{},{},{},{}},{{},{},{},{},{h2},{-h2+h3/2},{},{}},{{},{},{},{},{-h2+h3/2},{h2},{},{}},{{},{},{},{},{},{},{-h1+h3/2},{h1}},{{},{},{},{},{},{},{h1},{-h1+h3/2}},{{-h2+h3/2},{h2},{},{},{},{},{},{}},{{h2},{-h2+h3/2},{},{},{},{},{},{}}},Phi[1,4,1]**Phi[4,6,1]**Phi[6,7,1]**Phi[7,1,1]+Phi[2,4,1]**Phi[4,5,1]**Phi[5,7,1]**Phi[7,2,1]+Phi[1,3,1]**Phi[3,6,1]**Phi[6,8,1]**Phi[8,1,1]+Phi[2,3,1]**Phi[3,5,1]**Phi[5,8,1]**Phi[8,2,1],Phi[1,3,1]**Phi[3,5,1]**Phi[5,7,1]**Phi[7,1,1]+Phi[2,3,1]**Phi[3,6,1]**Phi[6,7,1]**Phi[7,2,1]+Phi[1,4,1]**Phi[4,5,1]**Phi[5,8,1]**Phi[8,1,1]+Phi[2,4,1]**Phi[4,6,1]**Phi[6,8,1]**Phi[8,2,1],{0,1},{1,0}},
{"PdP5b=L131/2",{{1,0},{0,1},{-1,2},{-1,1},{-1,0},{-1,-1},{0,-1},{1,-1},{1,0}},{{{},{},{},{h1},{},{},{h2},{-((4 h1)/5)-(4 h2)/5+(4 h3)/5}},{{},{},{-(h1/4)-(3 h2)/4+h3/2},{},{},{h1/20+(11 h2)/20+h3/5},{},{}},{{h1},{},{},{-((3 h1)/10)+(7 h2)/10+(3 h3)/10},{},{},{-((3 h1)/5)-(3 h2)/5+(3 h3)/5},{}},{{},{(11 h1)/20+h2/20+h3/5},{},{},{-(h1/4)-(3 h2)/4+h3/2},{},{},{-(h1/5)+(4 h2)/5+h3/5}},{{},{},{(11 h1)/20+h2/20+h3/5},{},{},{-((3 h1)/4)-h2/4+h3/2},{},{}},{{h2},{},{},{-((3 h1)/5)-(3 h2)/5+(3 h3)/5},{},{},{(7 h1)/10-(3 h2)/10+(3 h3)/10},{}},{{},{-((3 h1)/4)-h2/4+h3/2},{},{},{h1/20+(11 h2)/20+h3/5},{},{},{(4 h1)/5-h2/5+h3/5}},{{-((4 h1)/5)-(4 h2)/5+(4 h3)/5},{},{-(h1/5)+(4 h2)/5+h3/5},{},{},{(4 h1)/5-h2/5+h3/5},{},{}}},Phi[2,3,1]**Phi[3,4,1]**Phi[4,2,1]+Phi[1,4,1]**Phi[4,5,1]**Phi[5,6,1]**Phi[6,1,1]+Phi[2,6,1]**Phi[6,7,1]**Phi[7,2,1]+Phi[3,7,1]**Phi[5,3,1]**Phi[7,5,1]+Phi[1,7,1]**Phi[7,8,1]**Phi[8,1,1]+Phi[1,8,1]**Phi[3,1,1]**Phi[8,3,1]+Phi[4,8,1]**Phi[6,4,1]**Phi[8,6,1],Phi[3,4,1]**Phi[4,5,1]**Phi[5,3,1]+Phi[2,6,1]**Phi[4,2,1]**Phi[6,4,1]+Phi[1,7,1]**Phi[2,3,1]**Phi[3,1,1]**Phi[7,2,1]+Phi[5,6,1]**Phi[6,7,1]**Phi[7,5,1]+Phi[1,4,1]**Phi[4,8,1]**Phi[8,1,1]+Phi[3,7,1]**Phi[7,8,1]**Phi[8,3,1]+Phi[1,8,1]**Phi[6,1,1]**Phi[8,6,1],{0,1},{1,0}},
{"PdP5c=C^3/4x2",{{1,0},{0,1},{-1,2},{-1,1},{-1,0},{-1,-1},{-1,-2},{0,-1}},{{{},{h1},{},{h2},{},{},{-h1-h2+h3},{}},{{h1},{},{h2},{},{},{},{},{-h1-h2+h3}},{{-h1-h2+h3},{},{},{h1},{},{h2},{},{}},{{},{-h1-h2+h3},{h1},{},{h2},{},{},{}},{{},{},{-h1-h2+h3},{},{},{h1},{},{h2}},{{},{},{},{-h1-h2+h3},{h1},{},{h2},{}},{{},{h2},{},{},{-h1-h2+h3},{},{},{h1}},{{h2},{},{},{},{},{-h1-h2+h3},{h1},{}}},Phi[2,3,1]**Phi[3,4,1]**Phi[4,2,1]+Phi[1,4,1]**Phi[3,1,1]**Phi[4,3,1]+Phi[4,5,1]**Phi[5,6,1]**Phi[6,4,1]+Phi[3,6,1]**Phi[5,3,1]**Phi[6,5,1]+Phi[1,7,1]**Phi[2,1,1]**Phi[7,2,1]+Phi[1,2,1]**Phi[2,8,1]**Phi[8,1,1]+Phi[6,7,1]**Phi[7,8,1]**Phi[8,6,1]+Phi[5,8,1]**Phi[7,5,1]**Phi[8,7,1],Phi[1,2,1]**Phi[2,3,1]**Phi[3,1,1]+Phi[1,4,1]**Phi[2,1,1]**Phi[4,2,1]+Phi[3,4,1]**Phi[4,5,1]**Phi[5,3,1]+Phi[3,6,1]**Phi[4,3,1]**Phi[6,4,1]+Phi[5,6,1]**Phi[6,7,1]**Phi[7,5,1]+Phi[1,7,1]**Phi[7,8,1]**Phi[8,1,1]+Phi[5,8,1]**Phi[6,5,1]**Phi[8,6,1]+Phi[2,8,1]**Phi[7,2,1]**Phi[8,7,1],{-(1/2),Sqrt[3]/2},{1,0}},
{"PdP6=C^3/3x3",{{2,-1},{1,0},{0,1},{-1,2},{-1,1},{-1,0},{-1,-1},{0,-1},{1,-1}},{{{},{h1},{},{},{h2},{},{},{-h1-h2+h3},{}},{{},{},{-h1-h2+h3},{},{},{h1},{},{},{h2}},{{h2},{},{},{h1},{},{},{-h1-h2+h3},{},{}},{{},{h2},{},{},{-h1-h2+h3},{},{},{h1},{}},{{},{},{h2},{},{},{-h1-h2+h3},{},{},{h1}},{{h1},{},{},{-h1-h2+h3},{},{},{h2},{},{}},{{},{-h1-h2+h3},{},{},{h1},{},{},{h2},{}},{{},{},{h1},{},{},{h2},{},{},{-h1-h2+h3}},{{-h1-h2+h3},{},{},{h2},{},{},{h1},{},{}}},Phi[2,3,1]**Phi[3,4,1]**Phi[4,2,1]+Phi[1,5,1]**Phi[5,6,1]**Phi[6,1,1]+Phi[2,6,1]**Phi[6,7,1]**Phi[7,2,1]+Phi[3,7,1]**Phi[5,3,1]**Phi[7,5,1]+Phi[1,8,1]**Phi[3,1,1]**Phi[8,3,1]+Phi[4,8,1]**Phi[6,4,1]**Phi[8,6,1]+Phi[1,2,1]**Phi[2,9,1]**Phi[9,1,1]+Phi[4,5,1]**Phi[5,9,1]**Phi[9,4,1]+Phi[7,8,1]**Phi[8,9,1]**Phi[9,7,1],Phi[1,2,1]**Phi[2,3,1]**Phi[3,1,1]+Phi[3,4,1]**Phi[4,5,1]**Phi[5,3,1]+Phi[2,6,1]**Phi[4,2,1]**Phi[6,4,1]+Phi[5,6,1]**Phi[6,7,1]**Phi[7,5,1]+Phi[3,7,1]**Phi[7,8,1]**Phi[8,3,1]+Phi[1,8,1]**Phi[6,1,1]**Phi[8,6,1]+Phi[1,5,1]**Phi[5,9,1]**Phi[9,1,1]+Phi[4,8,1]**Phi[8,9,1]**Phi[9,4,1]+Phi[2,9,1]**Phi[7,2,1]**Phi[9,7,1],{-(1/2),Sqrt[3]/2},{1,0}},
{"L152",{{-1,-1},{0,-1},{2,0},{0,1}},{{{},{h1,h2},{},{-((13 h1)/14)-h2+(27 h3)/28},{},{}},{{},{},{-(h1/7)+h2+h3/14,(6 h1)/7+h3/14},{},{},{-((4 h1)/7)-h2+(11 h3)/14}},{{-((6 h1)/7)-h2+(13 h3)/14},{},{},{h2,h1},{},{}},{{},{-((6 h1)/7)-h2+(13 h3)/14},{},{},{(4 h1)/7+(3 h3)/14},{(5 h1)/14+h2-(5 h3)/28}},{{(5 h1)/14+h2-(5 h3)/28},{},{-((4 h1)/7)-h2+(11 h3)/14},{},{},{}},{{(4 h1)/7+(3 h3)/14},{},{},{},{-((11 h1)/14)+(11 h3)/28},{}}},Phi[1,2,1]**Phi[2,3,1]**Phi[3,1,1]+Phi[2,3,2]**Phi[3,4,1]**Phi[4,2,1]+Phi[1,4,1]**Phi[4,5,1]**Phi[5,1,1]+Phi[1,2,2]**Phi[2,6,1]**Phi[6,1,1]+Phi[3,4,2]**Phi[4,6,1]**Phi[5,3,1]**Phi[6,5,1],Phi[1,2,2]**Phi[2,3,2]**Phi[3,1,1]+Phi[2,3,1]**Phi[3,4,2]**Phi[4,2,1]+Phi[3,4,1]**Phi[4,5,1]**Phi[5,3,1]+Phi[1,4,1]**Phi[4,6,1]**Phi[6,1,1]+Phi[1,2,1]**Phi[2,6,1]**Phi[5,1,1]**Phi[6,5,1],{-(1/2),Sqrt[3]/2},{1,0}},
{"Y30",{{1,0},{0,2},{-1,1},{0,-1}},{{{},{h1,-h1+h3/2},{},{},{},{}},{{},{},{h2},{},{-h2+h3/2},{}},{{},{},{},{h1,-h1+h3/2},{},{}},{{-h2+h3/2},{},{},{},{h2},{}},{{},{},{},{},{},{h1,-h1+h3/2}},{{h2},{},{-h2+h3/2},{},{},{}}},Phi[1,2,1]**Phi[2,3,1]**Phi[3,4,2]**Phi[4,1,1]+Phi[1,2,2]**Phi[2,5,1]**Phi[5,6,1]**Phi[6,1,1]+Phi[3,4,1]**Phi[4,5,1]**Phi[5,6,2]**Phi[6,3,1],Phi[1,2,2]**Phi[2,3,1]**Phi[3,4,1]**Phi[4,1,1]+Phi[1,2,1]**Phi[2,5,1]**Phi[5,6,2]**Phi[6,1,1]+Phi[3,4,2]**Phi[4,5,1]**Phi[5,6,1]**Phi[6,3,1],{1,0},{0,1}},
{"Y31",{{1,0},{0,2},{-1,0},{0,-1}},{{{},{h1,-h1-(3 h2)/5+(4 h3)/5},{},{},{h2},{}},{{},{},{-((8 h2)/5)+(4 h3)/5},{},{},{h2}},{{},{},{},{h1+(2 h2)/5-h3/5,-h1-h2/5+(3 h3)/5},{},{}},{{(9 h2)/5-(2 h3)/5},{},{},{},{-((8 h2)/5)+(4 h3)/5},{}},{{},{},{},{},{},{h1,-h1-(3 h2)/5+(4 h3)/5}},{{h1-(2 h2)/5+h3/5,-h1-h2+h3},{},{(9 h2)/5-(2 h3)/5},{},{},{}}},Phi[1,2,2]**Phi[2,3,1]**Phi[3,4,1]**Phi[4,1,1]+Phi[1,2,2]**Phi[2,6,1]**Phi[6,1,1]+Phi[1,5,1]**Phi[5,6,1]**Phi[6,1,2]+Phi[3,4,1]**Phi[4,5,1]**Phi[5,6,2]**Phi[6,3,1],Phi[1,2,1]**Phi[2,3,1]**Phi[3,4,2]**Phi[4,1,1]+Phi[1,5,1]**Phi[5,6,2]**Phi[6,1,1]+Phi[1,2,1]**Phi[2,6,1]**Phi[6,1,2]+Phi[3,4,2]**Phi[4,5,1]**Phi[5,6,1]**Phi[6,3,1],{1,0},{0,1}},
{"Y32=L153",{{-1,0},{-1,-1},{0,-1},{2,2}},{{{},{h1,h2},{},{},{},{}},{{},{},{(7 h1)/4+(3 h2)/4-(3 h3)/8,(3 h1)/4+(7 h2)/4-(3 h3)/8},{},{-((15 h1)/4)-(15 h2)/4+(19 h3)/8},{}},{{-((7 h1)/4)-(7 h2)/4+(11 h3)/8},{},{},{(3 h1)/2+h2/2-h3/4,h1/2+(3 h2)/2-h3/4},{},{}},{{},{-((9 h1)/4)-(9 h2)/4+(13 h3)/8},{},{},{(7 h1)/4+(3 h2)/4-(3 h3)/8,(3 h1)/4+(7 h2)/4-(3 h3)/8},{}},{{},{},{-((9 h1)/4)-(9 h2)/4+(13 h3)/8},{},{},{h1,h2}},{{(11 h1)/4+(11 h2)/4-(11 h3)/8},{},{},{-((7 h1)/4)-(7 h2)/4+(11 h3)/8},{},{}}},Phi[1,2,1]**Phi[2,3,2]**Phi[3,1,1]+Phi[2,3,1]**Phi[3,4,2]**Phi[4,2,1]+Phi[3,4,1]**Phi[4,5,2]**Phi[5,3,1]+Phi[1,2,2]**Phi[2,5,1]**Phi[5,6,1]**Phi[6,1,1]+Phi[4,5,1]**Phi[5,6,2]**Phi[6,4,1],Phi[1,2,2]**Phi[2,3,1]**Phi[3,1,1]+Phi[2,3,2]**Phi[3,4,1]**Phi[4,2,1]+Phi[3,4,2]**Phi[4,5,1]**Phi[5,3,1]+Phi[1,2,1]**Phi[2,5,1]**Phi[5,6,2]**Phi[6,1,1]+Phi[4,5,2]**Phi[5,6,1]**Phi[6,4,1],{1/2,Sqrt[3]/2},{1,0}},
{"C^3/(1,1,3)",{{-1,0},{0,-1},{2,2}},{{{},{h1,h2},{},{-h1-h2+h3},{}},{{},{},{h1,h2},{},{-h1-h2+h3}},{{-h1-h2+h3},{},{},{h1,h2},{}},{{},{-h1-h2+h3},{},{},{h1,h2}},{{h1,h2},{},{-h1-h2+h3},{},{}}},Phi[1,2,1]**Phi[2,3,2]**Phi[3,1,1]+Phi[2,3,1]**Phi[3,4,2]**Phi[4,2,1]+Phi[1,2,2]**Phi[2,5,1]**Phi[5,1,1]+Phi[1,4,1]**Phi[4,5,1]**Phi[5,1,2]+Phi[3,4,1]**Phi[4,5,2]**Phi[5,3,1],Phi[1,2,2]**Phi[2,3,1]**Phi[3,1,1]+Phi[2,3,2]**Phi[3,4,1]**Phi[4,2,1]+Phi[1,4,1]**Phi[4,5,2]**Phi[5,1,1]+Phi[1,2,1]**Phi[2,5,1]**Phi[5,1,2]+Phi[3,4,2]**Phi[4,5,1]**Phi[5,3,1],{-(1/2),Sqrt[3]/2},{1,0}},
{"C^3/(1,1,4)",{{-1,0},{0,-1},{1,4}},{{{},{h1,h2},{},{},{-h1-h2+h3},{}},{{},{},{h1,h2},{},{},{-h1-h2+h3}},{{-h1-h2+h3},{},{},{h1,h2},{},{}},{{},{-h1-h2+h3},{},{},{h1,h2},{}},{{},{},{-h1-h2+h3},{},{},{h1,h2}},{{h1,h2},{},{},{-h1-h2+h3},{},{}}},Phi[1,2,1]**Phi[2,3,2]**Phi[3,1,1]+Phi[2,3,1]**Phi[3,4,2]**Phi[4,2,1]+Phi[3,4,1]**Phi[4,5,2]**Phi[5,3,1]+Phi[1,2,2]**Phi[2,6,1]**Phi[6,1,1]+Phi[1,5,1]**Phi[5,6,1]**Phi[6,1,2]+Phi[4,5,1]**Phi[5,6,2]**Phi[6,4,1],Phi[1,2,2]**Phi[2,3,1]**Phi[3,1,1]+Phi[2,3,2]**Phi[3,4,1]**Phi[4,2,1]+Phi[3,4,2]**Phi[4,5,1]**Phi[5,3,1]+Phi[1,5,1]**Phi[5,6,2]**Phi[6,1,1]+Phi[1,2,1]**Phi[2,6,1]**Phi[6,1,2]+Phi[4,5,2]**Phi[5,6,1]**Phi[6,4,1],{-(1/2),Sqrt[3]/2},{1,0}}
};



End[];
EndPackage[]
