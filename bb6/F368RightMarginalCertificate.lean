import F368CompactProduct
import F368FatalProductCertificate

namespace BB6.F368.RightMarginalCertificate
open BB6.F368.FiniteProduct (Row Model Follows)
open BB6.F368.CompactProduct
open BB6.F368.FatalProductCertificate (allowed model)
def safe := asCompact allowed
set_option maxHeartbeats 9000000
set_option maxRecDepth 12000

private theorem mergeChecks {p : Nat → Bool} {s m n : Nat}
    (L : (List.range' s m).all p = true) (R : (List.range' (s + m) n).all p = true) :
    (List.range' s (m+n)).all p = true := by
  rw [← List.range'_append_1, List.all_append, L, R]
  rfl

def targetSize : Nat := 72
private def targetBlock0 : Array (Array Nat) := #[#[0,1,2],#[3,2,2],#[2,2,2],#[2,4,2],#[5,6,2],#[2,7,2],#[8,9,2],#[10,11,2],#[2,12,2],#[13,2,2],#[2,14,2],#[15,16,2],#[17,18,2],#[2,19,2],#[20,11,2],#[2,21,2],#[22,2,2],#[2,23,2],#[2,24,2],#[25,26,27],#[2,28,2],#[29,30,2],#[2,31,2],#[32,2,33],#[32,2,2],#[2,34,2],#[35,2,2],#[2,36,2],#[37,38,2],#[2,39,2],#[40,41,2],#[37,16,2]]
private def targetBlock1 : Array (Array Nat) := #[#[2,42,2],#[36,2,2],#[43,11,27],#[2,44,2],#[36,36,2],#[2,45,2],#[46,16,2],#[47,11,33],#[2,48,2],#[49,2,2],#[50,2,2],#[2,51,2],#[52,26,2],#[37,53,2],#[2,54,2],#[2,55,2],#[56,30,2],#[2,57,2],#[2,58,2],#[37,53,33],#[2,59,2],#[60,16,2],#[43,61,2],#[62,11,33],#[2,63,2],#[52,26,27],#[2,2,33],#[29,11,64],#[2,65,2],#[40,16,2],#[2,66,2],#[47,11,64]]
private def targetBlock2 : Array (Array Nat) := #[#[36,36,2],#[37,67,2],#[43,11,33],#[68,16,2],#[2,69,2],#[70,67,2],#[2,71,2],#[37,53,27]]
private def targetAccept0 : Array Bool := #[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]
private def targetAccept1 : Array Bool := #[false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]
private def targetAccept2 : Array Bool := #[false,false,false,false,false,false,false,false]
def target : CompactDFA := pack 72 #[targetBlock0,targetBlock1,targetBlock2] #[targetAccept0,targetAccept1,targetAccept2]
private def noPKData0 : Array Row := #[⟨⟨0,0,0⟩,[3,4,5]⟩,⟨⟨1,0,0⟩,[6,7]⟩,⟨⟨2,0,0⟩,[8]⟩,⟨⟨0,1,0⟩,[]⟩,⟨⟨1,1,0⟩,[]⟩,⟨⟨0,2,1⟩,[9,10,11]⟩,⟨⟨2,1,0⟩,[]⟩,⟨⟨3,2,0⟩,[12]⟩,⟨⟨4,2,0⟩,[13,14]⟩,⟨⟨0,3,3⟩,[11,15,16]⟩,⟨⟨1,3,3⟩,[17,18]⟩,⟨⟨0,1,2⟩,[]⟩,⟨⟨5,1,0⟩,[]⟩,⟨⟨6,3,0⟩,[19]⟩,⟨⟨7,1,0⟩,[]⟩,⟨⟨1,1,2⟩,[]⟩,⟨⟨0,4,4⟩,[20,21,22]⟩,⟨⟨2,1,3⟩,[]⟩,⟨⟨3,4,3⟩,[23]⟩,⟨⟨8,4,0⟩,[24,25,26]⟩,⟨⟨0,5,5⟩,[11,15,27]⟩,⟨⟨1,5,5⟩,[28,29]⟩,⟨⟨0,6,6⟩,[30,31,32]⟩,⟨⟨5,6,3⟩,[33,34]⟩,⟨⟨10,5,0⟩,[35]⟩,⟨⟨11,6,0⟩,[36]⟩,⟨⟨12,7,0⟩,[37,38]⟩,⟨⟨0,8,7⟩,[39,40,41]⟩,⟨⟨2,1,5⟩,[]⟩,⟨⟨3,8,5⟩,[42]⟩,⟨⟨0,9,8⟩,[11,15,43]⟩,⟨⟨1,9,8⟩,[44,45]⟩,⟨⟨0,10,9⟩,[46,47,11]⟩,⟨⟨6,9,3⟩,[48]⟩,⟨⟨7,10,3⟩,[49]⟩,⟨⟨15,8,0⟩,[50,51,52]⟩,⟨⟨16,10,0⟩,[53,54]⟩,⟨⟨17,11,0⟩,[55,56]⟩,⟨⟨18,1,0⟩,[]⟩,⟨⟨0,12,10⟩,[11,15,57]⟩,⟨⟨1,12,10⟩,[58,59]⟩,⟨⟨0,13,11⟩,[60,61,62]⟩,⟨⟨5,13,5⟩,[63,64]⟩,⟨⟨0,14,12⟩,[65,66,67]⟩,⟨⟨2,1,8⟩,[]⟩,⟨⟨3,14,8⟩,[68]⟩,⟨⟨0,15,13⟩,[11,15,69]⟩,⟨⟨1,15,13⟩,[70,71]⟩,⟨⟨8,14,3⟩,[72,73,74]⟩,⟨⟨9,1,3⟩,[]⟩,⟨⟨21,12,4⟩,[75]⟩,⟨⟨22,13,4⟩,[76]⟩,⟨⟨23,1,0⟩,[]⟩,⟨⟨24,15,3⟩,[77]⟩,⟨⟨25,1,3⟩,[]⟩,⟨⟨26,1,0⟩,[]⟩,⟨⟨27,1,2⟩,[]⟩,⟨⟨0,16,14⟩,[78,79,41]⟩,⟨⟨2,1,10⟩,[]⟩,⟨⟨3,16,10⟩,[80]⟩,⟨⟨0,17,15⟩,[11,15,81]⟩,⟨⟨1,17,15⟩,[82,83]⟩,⟨⟨0,18,16⟩,[84,85,11]⟩,⟨⟨6,17,5⟩,[86]⟩]
private def noPKData1 : Array Row := #[⟨⟨7,18,5⟩,[87]⟩,⟨⟨0,19,17⟩,[11,15,88]⟩,⟨⟨1,19,17⟩,[89,90]⟩,⟨⟨0,20,18⟩,[11,15,91]⟩,⟨⟨5,20,8⟩,[92,93]⟩,⟨⟨0,21,19⟩,[94,95,96]⟩,⟨⟨2,1,13⟩,[]⟩,⟨⟨3,21,13⟩,[97]⟩,⟨⟨10,19,3⟩,[98]⟩,⟨⟨11,20,3⟩,[99]⟩,⟨⟨12,1,3⟩,[]⟩,⟨⟨31,16,4⟩,[100,101,102]⟩,⟨⟨32,18,4⟩,[103,104]⟩,⟨⟨34,21,3⟩,[105,106,107]⟩,⟨⟨0,22,20⟩,[11,15,108]⟩,⟨⟨1,22,20⟩,[109,110]⟩,⟨⟨5,13,10⟩,[111,112]⟩,⟨⟨0,23,21⟩,[113,114,115]⟩,⟨⟨2,1,15⟩,[]⟩,⟨⟨3,23,15⟩,[116]⟩,⟨⟨0,24,22⟩,[11,15,117]⟩,⟨⟨1,24,22⟩,[118,119]⟩,⟨⟨8,23,5⟩,[120,121,122]⟩,⟨⟨9,1,5⟩,[]⟩,⟨⟨0,25,23⟩,[123,124,11]⟩,⟨⟨2,1,17⟩,[]⟩,⟨⟨3,25,17⟩,[125]⟩,⟨⟨0,26,24⟩,[126,127,11]⟩,⟨⟨6,1,8⟩,[]⟩,⟨⟨7,26,8⟩,[128]⟩,⟨⟨0,27,25⟩,[11,15,129]⟩,⟨⟨1,27,25⟩,[130,131]⟩,⟨⟨0,28,26⟩,[132,133,11]⟩,⟨⟨5,28,13⟩,[134,135]⟩,⟨⟨15,25,3⟩,[136,137,138]⟩,⟨⟨16,26,3⟩,[139,140]⟩,⟨⟨37,22,4⟩,[141]⟩,⟨⟨38,13,4⟩,[142]⟩,⟨⟨39,1,4⟩,[]⟩,⟨⟨37,24,4⟩,[143]⟩,⟨⟨38,1,4⟩,[]⟩,⟨⟨24,27,5⟩,[144]⟩,⟨⟨25,28,5⟩,[145]⟩,⟨⟨42,29,3⟩,[146,147]⟩,⟨⟨0,30,28⟩,[148,149,150]⟩,⟨⟨2,1,20⟩,[]⟩,⟨⟨3,30,20⟩,[151]⟩,⟨⟨6,17,10⟩,[152]⟩,⟨⟨7,18,10⟩,[153]⟩,⟨⟨0,31,29⟩,[11,15,154]⟩,⟨⟨1,31,29⟩,[155,156]⟩,⟨⟨0,32,30⟩,[157,158,159]⟩,⟨⟨5,32,15⟩,[160,161]⟩,⟨⟨0,33,31⟩,[162,163,164]⟩,⟨⟨2,1,22⟩,[]⟩,⟨⟨3,33,22⟩,[165]⟩,⟨⟨10,31,5⟩,[166]⟩,⟨⟨11,32,5⟩,[167]⟩,⟨⟨12,1,5⟩,[]⟩,⟨⟨0,34,32⟩,[11,15,168]⟩,⟨⟨1,34,32⟩,[169,170]⟩,⟨⟨5,1,17⟩,[]⟩,⟨⟨0,36,32⟩,[11,15,171]⟩,⟨⟨1,36,32⟩,[169,172]⟩]
private def noPKData2 : Array Row := #[⟨⟨9,1,8⟩,[]⟩,⟨⟨0,37,34⟩,[173,174,41]⟩,⟨⟨2,1,25⟩,[]⟩,⟨⟨3,37,25⟩,[175]⟩,⟨⟨0,38,35⟩,[11,15,176]⟩,⟨⟨1,38,35⟩,[177,178]⟩,⟨⟨6,38,13⟩,[179]⟩,⟨⟨7,1,13⟩,[]⟩,⟨⟨21,34,7⟩,[180]⟩,⟨⟨22,1,7⟩,[]⟩,⟨⟨23,35,3⟩,[181,182]⟩,⟨⟨24,36,5⟩,[183]⟩,⟨⟨25,1,5⟩,[]⟩,⟨⟨43,30,4⟩,[184,185,186]⟩,⟨⟨44,18,4⟩,[187,188]⟩,⟨⟨43,33,4⟩,[189,190,191]⟩,⟨⟨34,37,5⟩,[192,193,194]⟩,⟨⟨35,1,5⟩,[]⟩,⟨⟨18,1,5⟩,[]⟩,⟨⟨17,39,5⟩,[195,56]⟩,⟨⟨0,31,37⟩,[11,15,196]⟩,⟨⟨1,31,37⟩,[197,198]⟩,⟨⟨0,13,38⟩,[199,200,62]⟩,⟨⟨5,13,20⟩,[201,202]⟩,⟨⟨8,23,10⟩,[203,204,205]⟩,⟨⟨9,1,10⟩,[]⟩,⟨⟨0,40,39⟩,[206,207,41]⟩,⟨⟨2,1,29⟩,[]⟩,⟨⟨3,40,29⟩,[208]⟩,⟨⟨0,41,40⟩,[11,15,209]⟩,⟨⟨1,41,40⟩,[210,211]⟩,⟨⟨0,18,41⟩,[212,213,11]⟩,⟨⟨6,41,15⟩,[214]⟩,⟨⟨7,18,15⟩,[215]⟩,⟨⟨0,42,37⟩,[11,15,216]⟩,⟨⟨1,42,37⟩,[197,217]⟩,⟨⟨0,28,16⟩,[218,219,11]⟩,⟨⟨5,28,22⟩,[220,221]⟩,⟨⟨15,40,5⟩,[222,223,224]⟩,⟨⟨16,18,5⟩,[225,226]⟩,⟨⟨0,43,42⟩,[227,228,11]⟩,⟨⟨2,1,32⟩,[]⟩,⟨⟨3,43,32⟩,[229]⟩,⟨⟨0,45,42⟩,[230,231,11]⟩,⟨⟨3,45,32⟩,[229]⟩,⟨⟨0,31,43⟩,[11,15,232]⟩,⟨⟨1,31,43⟩,[233,234]⟩,⟨⟨5,13,25⟩,[235,236]⟩,⟨⟨0,47,44⟩,[237,238,96]⟩,⟨⟨2,1,35⟩,[]⟩,⟨⟨3,47,35⟩,[239]⟩,⟨⟨8,47,13⟩,[189,190,240]⟩,⟨⟨31,43,7⟩,[241,242,243]⟩,⟨⟨33,44,7⟩,[244,245]⟩,⟨⟨33,1,7⟩,[]⟩,⟨⟨34,45,5⟩,[246,226,247]⟩,⟨⟨10,31,13⟩,[248]⟩,⟨⟨11,13,13⟩,[249]⟩,⟨⟨48,1,4⟩,[]⟩,⟨⟨13,24,2⟩,[250]⟩,⟨⟨14,1,2⟩,[]⟩,⟨⟨10,42,13⟩,[251]⟩,⟨⟨11,28,13⟩,[252]⟩,⟨⟨48,29,4⟩,[253,254]⟩]
private def noPKData3 : Array Row := #[⟨⟨24,31,10⟩,[255]⟩,⟨⟨25,13,10⟩,[256]⟩,⟨⟨42,46,5⟩,[257,258]⟩,⟨⟨26,48,5⟩,[259,260]⟩,⟨⟨0,40,45⟩,[148,149,261]⟩,⟨⟨2,1,37⟩,[]⟩,⟨⟨3,40,37⟩,[262]⟩,⟨⟨0,17,46⟩,[11,15,263]⟩,⟨⟨1,17,46⟩,[264,265]⟩,⟨⟨6,17,20⟩,[266]⟩,⟨⟨7,18,20⟩,[267]⟩,⟨⟨10,31,10⟩,[268]⟩,⟨⟨11,32,10⟩,[269]⟩,⟨⟨12,1,10⟩,[]⟩,⟨⟨0,31,47⟩,[11,15,270]⟩,⟨⟨1,31,47⟩,[271,272]⟩,⟨⟨5,13,29⟩,[273,274]⟩,⟨⟨0,49,48⟩,[275,276,115]⟩,⟨⟨2,1,40⟩,[]⟩,⟨⟨3,49,40⟩,[277]⟩,⟨⟨0,24,49⟩,[11,15,278]⟩,⟨⟨1,24,49⟩,[279,280]⟩,⟨⟨8,49,15⟩,[281,282,283]⟩,⟨⟨9,1,15⟩,[]⟩,⟨⟨0,50,45⟩,[148,149,261]⟩,⟨⟨3,50,37⟩,[262]⟩,⟨⟨0,38,22⟩,[11,15,284]⟩,⟨⟨1,38,22⟩,[118,285]⟩,⟨⟨6,38,22⟩,[286]⟩,⟨⟨7,1,22⟩,[]⟩,⟨⟨21,31,14⟩,[287]⟩,⟨⟨22,13,14⟩,[288]⟩,⟨⟨23,35,5⟩,[260,289]⟩,⟨⟨24,24,10⟩,[290]⟩,⟨⟨25,1,10⟩,[]⟩,⟨⟨0,51,50⟩,[11,15,291]⟩,⟨⟨1,51,50⟩,[292,293]⟩,⟨⟨5,1,32⟩,[]⟩,⟨⟨0,52,50⟩,[11,15,294]⟩,⟨⟨1,52,50⟩,[292,295]⟩,⟨⟨0,40,51⟩,[148,149,261]⟩,⟨⟨2,1,43⟩,[]⟩,⟨⟨3,40,43⟩,[296]⟩,⟨⟨6,17,25⟩,[297]⟩,⟨⟨7,18,25⟩,[298]⟩,⟨⟨0,42,52⟩,[11,15,299]⟩,⟨⟨1,42,52⟩,[300,301]⟩,⟨⟨5,28,35⟩,[302,303]⟩,⟨⟨12,1,13⟩,[]⟩,⟨⟨37,51,7⟩,[304]⟩,⟨⟨38,1,7⟩,[]⟩,⟨⟨39,1,7⟩,[]⟩,⟨⟨40,48,7⟩,[305,306]⟩,⟨⟨41,44,7⟩,[307,308]⟩,⟨⟨24,52,10⟩,[309]⟩,⟨⟨42,1,5⟩,[]⟩,⟨⟨15,40,13⟩,[310,311,312]⟩,⟨⟨16,18,13⟩,[313,314]⟩,⟨⟨19,33,2⟩,[315,316,317]⟩,⟨⟨15,50,13⟩,[310,311,318]⟩,⟨⟨16,1,13⟩,[]⟩,⟨⟨17,1,13⟩,[]⟩,⟨⟨18,39,13⟩,[319,320]⟩,⟨⟨34,40,10⟩,[321,322,323]⟩]
private def noPKData4 : Array Row := #[⟨⟨35,18,10⟩,[324,325]⟩,⟨⟨18,53,10⟩,[326,327]⟩,⟨⟨17,44,10⟩,[328,308]⟩,⟨⟨33,48,14⟩,[329,330]⟩,⟨⟨33,44,14⟩,[329,330]⟩,⟨⟨0,13,53⟩,[331,332,62]⟩,⟨⟨5,13,37⟩,[333,334]⟩,⟨⟨0,23,54⟩,[173,174,335]⟩,⟨⟨2,1,46⟩,[]⟩,⟨⟨3,23,46⟩,[336]⟩,⟨⟨8,23,20⟩,[337,338,339]⟩,⟨⟨9,1,20⟩,[]⟩,⟨⟨15,40,10⟩,[340,341,342]⟩,⟨⟨16,18,10⟩,[343,344]⟩,⟨⟨0,40,55⟩,[345,346,41]⟩,⟨⟨2,1,47⟩,[]⟩,⟨⟨3,40,47⟩,[347]⟩,⟨⟨6,17,29⟩,[348]⟩,⟨⟨7,18,29⟩,[349]⟩,⟨⟨0,42,56⟩,[11,15,350]⟩,⟨⟨1,42,56⟩,[351,352]⟩,⟨⟨5,32,40⟩,[353,354]⟩,⟨⟨0,33,57⟩,[237,238,96]⟩,⟨⟨2,1,49⟩,[]⟩,⟨⟨3,33,49⟩,[355]⟩,⟨⟨10,42,15⟩,[356]⟩,⟨⟨11,32,15⟩,[357]⟩,⟨⟨12,1,15⟩,[]⟩,⟨⟨0,47,31⟩,[162,163,164]⟩,⟨⟨3,47,22⟩,[165]⟩,⟨⟨8,47,22⟩,[358,359,360]⟩,⟨⟨31,40,14⟩,[361,362,363]⟩,⟨⟨32,18,14⟩,[364,365]⟩,⟨⟨33,1,14⟩,[]⟩,⟨⟨34,33,10⟩,[366,367,368]⟩,⟨⟨0,55,58⟩,[11,15,11]⟩,⟨⟨2,1,50⟩,[]⟩,⟨⟨3,55,50⟩,[369]⟩,⟨⟨0,56,58⟩,[11,15,11]⟩,⟨⟨3,56,50⟩,[369]⟩,⟨⟨5,13,43⟩,[370,371]⟩,⟨⟨8,23,25⟩,[372,373,374]⟩,⟨⟨9,1,25⟩,[]⟩,⟨⟨0,50,59⟩,[113,114,41]⟩,⟨⟨2,1,52⟩,[]⟩,⟨⟨3,50,52⟩,[375]⟩,⟨⟨6,38,35⟩,[376]⟩,⟨⟨7,1,35⟩,[]⟩,⟨⟨43,55,7⟩,[377,378,379]⟩,⟨⟨46,48,7⟩,[380,308]⟩,⟨⟨45,44,7⟩,[381]⟩,⟨⟨47,48,7⟩,[382,383]⟩,⟨⟨27,44,2⟩,[380,308]⟩,⟨⟨34,56,10⟩,[384,344,385]⟩,⟨⟨21,31,34⟩,[386]⟩,⟨⟨22,13,34⟩,[387]⟩,⟨⟨23,35,13⟩,[388,389]⟩,⟨⟨24,24,25⟩,[390]⟩,⟨⟨25,1,25⟩,[]⟩,⟨⟨13,42,2⟩,[391]⟩,⟨⟨14,28,2⟩,[392]⟩,⟨⟨30,29,2⟩,[56,393]⟩,⟨⟨23,54,13⟩,[388,388]⟩,⟨⟨28,48,13⟩,[394,395]⟩]
private def noPKData5 : Array Row := #[⟨⟨29,1,13⟩,[]⟩,⟨⟨24,31,20⟩,[396]⟩,⟨⟨25,13,20⟩,[397]⟩,⟨⟨42,35,10⟩,[398,399]⟩,⟨⟨21,24,28⟩,[400]⟩,⟨⟨22,1,28⟩,[]⟩,⟨⟨28,57,10⟩,[401,402]⟩,⟨⟨29,58,10⟩,[403]⟩,⟨⟨26,48,10⟩,[404,405]⟩,⟨⟨40,48,14⟩,[406,407]⟩,⟨⟨41,44,14⟩,[408,308]⟩,⟨⟨0,17,60⟩,[11,15,409]⟩,⟨⟨1,17,60⟩,[410,411]⟩,⟨⟨6,17,37⟩,[412]⟩,⟨⟨7,18,37⟩,[413]⟩,⟨⟨0,32,61⟩,[157,158,62]⟩,⟨⟨5,32,46⟩,[414,415]⟩,⟨⟨10,31,20⟩,[416]⟩,⟨⟨11,32,20⟩,[417]⟩,⟨⟨12,1,20⟩,[]⟩,⟨⟨21,31,28⟩,[418]⟩,⟨⟨22,13,28⟩,[419]⟩,⟨⟨23,35,10⟩,[405,420]⟩,⟨⟨24,24,20⟩,[421]⟩,⟨⟨25,1,20⟩,[]⟩,⟨⟨0,31,62⟩,[11,15,422]⟩,⟨⟨1,31,62⟩,[423,424]⟩,⟨⟨5,13,47⟩,[425,426]⟩,⟨⟨8,23,29⟩,[427,428,429]⟩,⟨⟨9,1,29⟩,[]⟩,⟨⟨0,50,63⟩,[206,207,41]⟩,⟨⟨2,1,56⟩,[]⟩,⟨⟨3,50,56⟩,[430]⟩,⟨⟨6,41,40⟩,[431]⟩,⟨⟨7,18,40⟩,[432]⟩,⟨⟨5,28,49⟩,[433,434]⟩,⟨⟨15,50,15⟩,[435,436,437]⟩,⟨⟨16,18,15⟩,[438,439]⟩,⟨⟨10,42,22⟩,[440]⟩,⟨⟨11,28,22⟩,[441]⟩,⟨⟨12,1,22⟩,[]⟩,⟨⟨37,31,14⟩,[442]⟩,⟨⟨38,13,14⟩,[443]⟩,⟨⟨39,35,14⟩,[407,444]⟩,⟨⟨37,24,14⟩,[445]⟩,⟨⟨38,1,14⟩,[]⟩,⟨⟨24,42,20⟩,[446]⟩,⟨⟨25,28,20⟩,[447]⟩,⟨⟨42,29,10⟩,[402,448]⟩,⟨⟨5,1,50⟩,[]⟩,⟨⟨6,17,43⟩,[449]⟩,⟨⟨7,18,43⟩,[450]⟩,⟨⟨10,31,25⟩,[451]⟩,⟨⟨11,32,25⟩,[452]⟩,⟨⟨12,1,25⟩,[]⟩,⟨⟨5,13,52⟩,[453,454]⟩,⟨⟨8,47,35⟩,[455,456,457]⟩,⟨⟨10,1,22⟩,[]⟩,⟨⟨11,1,22⟩,[]⟩,⟨⟨48,35,7⟩,[458,459]⟩,⟨⟨27,48,2⟩,[380,308]⟩,⟨⟨36,48,22⟩,[460,458]⟩,⟨⟨49,48,22⟩,[461,462]⟩,⟨⟨49,44,22⟩,[461,462]⟩]
private def noPKData6 : Array Row := #[⟨⟨24,1,20⟩,[]⟩,⟨⟨42,59,10⟩,[463,399]⟩,⟨⟨31,40,34⟩,[464,465,466]⟩,⟨⟨32,18,34⟩,[467,468]⟩,⟨⟨33,44,34⟩,[469,470]⟩,⟨⟨33,1,34⟩,[]⟩,⟨⟨34,33,25⟩,[471,472,473]⟩,⟨⟨19,50,2⟩,[474,475,476]⟩,⟨⟨20,1,2⟩,[]⟩,⟨⟨27,39,2⟩,[380,56]⟩,⟨⟨17,48,25⟩,[477,308]⟩,⟨⟨18,44,25⟩,[478,479]⟩,⟨⟨34,40,20⟩,[480,481,482]⟩,⟨⟨35,18,20⟩,[483,484]⟩,⟨⟨18,44,20⟩,[485,486]⟩,⟨⟨17,1,20⟩,[]⟩,⟨⟨31,33,28⟩,[487,488,489]⟩,⟨⟨17,60,20⟩,[490,491]⟩,⟨⟨18,1,20⟩,[]⟩,⟨⟨36,61,28⟩,[492,493]⟩,⟨⟨33,48,28⟩,[494,495]⟩,⟨⟨33,44,28⟩,[494,495]⟩,⟨⟨46,48,14⟩,[380,308]⟩,⟨⟨45,44,14⟩,[381]⟩,⟨⟨47,48,14⟩,[382,383]⟩,⟨⟨0,23,65⟩,[148,149,496]⟩,⟨⟨2,1,60⟩,[]⟩,⟨⟨3,23,60⟩,[497]⟩,⟨⟨8,23,37⟩,[498,499,500]⟩,⟨⟨9,1,37⟩,[]⟩,⟨⟨6,41,46⟩,[501]⟩,⟨⟨7,18,46⟩,[502]⟩,⟨⟨15,40,20⟩,[503,504,505]⟩,⟨⟨16,18,20⟩,[506,507]⟩,⟨⟨31,40,28⟩,[508,509,510]⟩,⟨⟨32,18,28⟩,[511,512]⟩,⟨⟨33,1,28⟩,[]⟩,⟨⟨34,33,20⟩,[513,514,515]⟩,⟨⟨0,40,66⟩,[173,174,41]⟩,⟨⟨2,1,62⟩,[]⟩,⟨⟨3,40,62⟩,[516]⟩,⟨⟨6,17,47⟩,[517]⟩,⟨⟨7,18,47⟩,[518]⟩,⟨⟨10,31,29⟩,[519]⟩,⟨⟨11,32,29⟩,[520]⟩,⟨⟨12,1,29⟩,[]⟩,⟨⟨5,13,56⟩,[521,522]⟩,⟨⟨8,49,40⟩,[523,524,525]⟩,⟨⟨9,1,40⟩,[]⟩,⟨⟨6,38,49⟩,[526]⟩,⟨⟨7,1,49⟩,[]⟩,⟨⟨21,31,39⟩,[527]⟩,⟨⟨22,13,39⟩,[528]⟩,⟨⟨23,54,15⟩,[529,529]⟩,⟨⟨24,24,29⟩,[530]⟩,⟨⟨25,1,29⟩,[]⟩,⟨⟨15,50,22⟩,[503,504,531]⟩,⟨⟨16,1,22⟩,[]⟩,⟨⟨43,40,14⟩,[532,533,534]⟩,⟨⟨44,18,14⟩,[187,188]⟩,⟨⟨46,1,14⟩,[]⟩,⟨⟨43,33,14⟩,[358,359,535]⟩,⟨⟨34,50,20⟩,[480,481,536]⟩,⟨⟨35,1,20⟩,[]⟩]
private def noPKData7 : Array Row := #[⟨⟨17,39,20⟩,[537,56]⟩,⟨⟨8,23,43⟩,[538,539,540]⟩,⟨⟨9,1,43⟩,[]⟩,⟨⟨15,40,25⟩,[541,542,543]⟩,⟨⟨16,18,25⟩,[544,545]⟩,⟨⟨6,17,52⟩,[546]⟩,⟨⟨7,18,52⟩,[547]⟩,⟨⟨10,42,35⟩,[548]⟩,⟨⟨11,28,35⟩,[549]⟩,⟨⟨12,1,35⟩,[]⟩,⟨⟨17,44,22⟩,[550,308]⟩,⟨⟨18,1,22⟩,[]⟩,⟨⟨18,48,22⟩,[551,552]⟩,⟨⟨50,48,22⟩,[553,554]⟩,⟨⟨51,44,22⟩,[555,556]⟩,⟨⟨18,62,20⟩,[557,558]⟩,⟨⟨37,31,34⟩,[559]⟩,⟨⟨38,13,34⟩,[560]⟩,⟨⟨39,35,34⟩,[561,562]⟩,⟨⟨37,24,34⟩,[563]⟩,⟨⟨38,1,34⟩,[]⟩,⟨⟨40,48,34⟩,[564,561]⟩,⟨⟨41,44,34⟩,[565,308]⟩,⟨⟨24,42,43⟩,[566]⟩,⟨⟨25,28,43⟩,[567]⟩,⟨⟨42,29,25⟩,[568,569]⟩,⟨⟨13,31,2⟩,[570]⟩,⟨⟨14,13,2⟩,[571]⟩,⟨⟨30,54,2⟩,[308,308]⟩,⟨⟨26,48,25⟩,[572,573]⟩,⟨⟨28,48,25⟩,[574,575]⟩,⟨⟨29,44,25⟩,[576]⟩,⟨⟨24,31,37⟩,[577]⟩,⟨⟨25,13,37⟩,[578]⟩,⟨⟨42,35,20⟩,[579,580]⟩,⟨⟨21,24,45⟩,[581]⟩,⟨⟨22,1,45⟩,[]⟩,⟨⟨28,48,20⟩,[582,579]⟩,⟨⟨29,44,20⟩,[583]⟩,⟨⟨37,42,28⟩,[584]⟩,⟨⟨38,28,28⟩,[585]⟩,⟨⟨39,29,28⟩,[586,587]⟩,⟨⟨26,57,20⟩,[588,589]⟩,⟨⟨27,58,2⟩,[590,56]⟩,⟨⟨18,63,28⟩,[591,592]⟩,⟨⟨17,39,28⟩,[593,594]⟩,⟨⟨40,48,28⟩,[595,596]⟩,⟨⟨41,44,28⟩,[597,308]⟩,⟨⟨0,32,67⟩,[598,599,62]⟩,⟨⟨5,32,60⟩,[600,601]⟩,⟨⟨10,31,37⟩,[602]⟩,⟨⟨11,32,37⟩,[603]⟩,⟨⟨12,1,37⟩,[]⟩,⟨⟨8,49,46⟩,[604,605,606]⟩,⟨⟨9,1,46⟩,[]⟩,⟨⟨21,31,45⟩,[607]⟩,⟨⟨22,13,45⟩,[608]⟩,⟨⟨23,35,20⟩,[609,589]⟩,⟨⟨24,24,37⟩,[610]⟩,⟨⟨25,1,37⟩,[]⟩,⟨⟨37,31,28⟩,[611]⟩,⟨⟨38,13,28⟩,[612]⟩,⟨⟨39,35,28⟩,[596,613]⟩,⟨⟨37,24,28⟩,[614]⟩]
private def noPKData8 : Array Row := #[⟨⟨38,1,28⟩,[]⟩,⟨⟨24,42,37⟩,[615]⟩,⟨⟨25,28,37⟩,[616]⟩,⟨⟨42,29,20⟩,[617,618]⟩,⟨⟨5,13,62⟩,[619,620]⟩,⟨⟨8,23,47⟩,[621,622,623]⟩,⟨⟨9,1,47⟩,[]⟩,⟨⟨15,40,29⟩,[624,625,626]⟩,⟨⟨16,18,29⟩,[627,628]⟩,⟨⟨6,17,56⟩,[629]⟩,⟨⟨7,18,56⟩,[630]⟩,⟨⟨10,42,40⟩,[631]⟩,⟨⟨11,32,40⟩,[632]⟩,⟨⟨12,1,40⟩,[]⟩,⟨⟨8,47,49⟩,[633,634,635]⟩,⟨⟨31,40,39⟩,[636,637,638]⟩,⟨⟨32,18,39⟩,[639,640]⟩,⟨⟨33,44,39⟩,[641,642]⟩,⟨⟨34,33,29⟩,[643,644,645]⟩,⟨⟨23,54,22⟩,[609,609]⟩,⟨⟨10,31,22⟩,[646]⟩,⟨⟨11,13,22⟩,[647]⟩,⟨⟨48,35,14⟩,[458,459]⟩,⟨⟨48,29,14⟩,[648,649]⟩,⟨⟨42,54,20⟩,[579,650]⟩,⟨⟨26,48,20⟩,[651,609]⟩,⟨⟨10,31,43⟩,[652]⟩,⟨⟨11,32,43⟩,[653]⟩,⟨⟨12,1,43⟩,[]⟩,⟨⟨21,31,51⟩,[654]⟩,⟨⟨22,13,51⟩,[655]⟩,⟨⟨23,35,25⟩,[573,656]⟩,⟨⟨24,24,43⟩,[657]⟩,⟨⟨25,1,43⟩,[]⟩,⟨⟨8,23,52⟩,[658,659,660]⟩,⟨⟨9,1,52⟩,[]⟩,⟨⟨15,50,35⟩,[661,662,663]⟩,⟨⟨16,1,35⟩,[]⟩,⟨⟨26,48,22⟩,[651,609]⟩,⟨⟨28,48,22⟩,[582,579]⟩,⟨⟨29,44,22⟩,[583]⟩,⟨⟨52,48,22⟩,[380,308]⟩,⟨⟨53,44,22⟩,[381]⟩,⟨⟨54,48,22⟩,[382,383]⟩,⟨⟨28,44,22⟩,[582,579]⟩,⟨⟨28,64,20⟩,[664,579]⟩,⟨⟨29,65,20⟩,[665]⟩,⟨⟨43,40,34⟩,[532,533,666]⟩,⟨⟨44,18,34⟩,[187,188]⟩,⟨⟨45,44,34⟩,[381]⟩,⟨⟨46,1,34⟩,[]⟩,⟨⟨43,33,34⟩,[358,359,667]⟩,⟨⟨46,48,34⟩,[380,308]⟩,⟨⟨47,48,34⟩,[382,383]⟩,⟨⟨34,50,43⟩,[480,481,668]⟩,⟨⟨35,1,43⟩,[]⟩,⟨⟨18,1,43⟩,[]⟩,⟨⟨17,39,43⟩,[669,56]⟩,⟨⟨19,40,2⟩,[474,475,670]⟩,⟨⟨20,18,2⟩,[187,188]⟩,⟨⟨33,48,51⟩,[671,672]⟩,⟨⟨33,44,51⟩,[671,672]⟩,⟨⟨17,48,43⟩,[669,308]⟩,⟨⟨18,44,43⟩,[673,674]⟩]
private def noPKData9 : Array Row := #[⟨⟨36,48,51⟩,[675,676]⟩,⟨⟨34,40,37⟩,[480,481,677]⟩,⟨⟨35,18,37⟩,[483,484]⟩,⟨⟨18,44,37⟩,[678,679]⟩,⟨⟨17,1,37⟩,[]⟩,⟨⟨31,33,45⟩,[680,681,682]⟩,⟨⟨17,48,37⟩,[683,308]⟩,⟨⟨36,48,45⟩,[684,685]⟩,⟨⟨43,50,28⟩,[532,533,686]⟩,⟨⟨44,1,28⟩,[]⟩,⟨⟨45,1,28⟩,[]⟩,⟨⟨46,39,28⟩,[380,56]⟩,⟨⟨33,60,45⟩,[687,688]⟩,⟨⟨33,1,45⟩,[]⟩,⟨⟨27,61,2⟩,[689,393]⟩,⟨⟨28,48,28⟩,[690,691]⟩,⟨⟨29,1,28⟩,[]⟩,⟨⟨26,48,28⟩,[692,693]⟩,⟨⟨27,1,36⟩,[]⟩,⟨⟨46,48,28⟩,[380,308]⟩,⟨⟨45,44,28⟩,[381]⟩,⟨⟨47,48,28⟩,[382,383]⟩,⟨⟨0,41,68⟩,[11,15,694]⟩,⟨⟨1,41,68⟩,[695,696]⟩,⟨⟨6,41,60⟩,[697]⟩,⟨⟨7,18,60⟩,[698]⟩,⟨⟨15,40,37⟩,[503,504,699]⟩,⟨⟨16,18,37⟩,[506,507]⟩,⟨⟨10,42,46⟩,[700]⟩,⟨⟨11,32,46⟩,[701]⟩,⟨⟨12,1,46⟩,[]⟩,⟨⟨31,40,45⟩,[702,703,704]⟩,⟨⟨32,18,45⟩,[705,706]⟩,⟨⟨33,44,45⟩,[707,708]⟩,⟨⟨34,33,37⟩,[513,514,709]⟩,⟨⟨43,40,28⟩,[532,533,710]⟩,⟨⟨44,18,28⟩,[187,188]⟩,⟨⟨46,1,28⟩,[]⟩,⟨⟨43,33,28⟩,[358,359,711]⟩,⟨⟨34,50,37⟩,[480,481,712]⟩,⟨⟨35,1,37⟩,[]⟩,⟨⟨18,1,37⟩,[]⟩,⟨⟨17,39,37⟩,[683,56]⟩,⟨⟨6,17,62⟩,[713]⟩,⟨⟨7,18,62⟩,[714]⟩,⟨⟨10,31,47⟩,[715]⟩,⟨⟨11,32,47⟩,[716]⟩,⟨⟨12,1,47⟩,[]⟩,⟨⟨21,31,55⟩,[717]⟩,⟨⟨22,13,55⟩,[718]⟩,⟨⟨23,35,29⟩,[719,720]⟩,⟨⟨24,24,47⟩,[721]⟩,⟨⟨25,1,47⟩,[]⟩,⟨⟨8,23,56⟩,[722,723,724]⟩,⟨⟨9,1,56⟩,[]⟩,⟨⟨15,50,40⟩,[725,726,727]⟩,⟨⟨16,18,40⟩,[728,729]⟩,⟨⟨10,42,49⟩,[730]⟩,⟨⟨11,28,49⟩,[731]⟩,⟨⟨12,1,49⟩,[]⟩,⟨⟨37,31,39⟩,[732]⟩,⟨⟨38,13,39⟩,[733]⟩,⟨⟨39,35,39⟩,[734,735]⟩,⟨⟨37,24,39⟩,[736]⟩]
private def noPKData10 : Array Row := #[⟨⟨38,1,39⟩,[]⟩,⟨⟨40,48,39⟩,[737,734]⟩,⟨⟨41,44,39⟩,[738,308]⟩,⟨⟨24,42,47⟩,[739]⟩,⟨⟨25,28,47⟩,[740]⟩,⟨⟨42,29,29⟩,[741,742]⟩,⟨⟨15,40,22⟩,[503,504,743]⟩,⟨⟨16,18,22⟩,[506,507]⟩,⟨⟨17,1,22⟩,[]⟩,⟨⟨18,39,22⟩,[551,744]⟩,⟨⟨17,44,37⟩,[683,308]⟩,⟨⟨33,48,45⟩,[707,708]⟩,⟨⟨15,40,43⟩,[503,504,745]⟩,⟨⟨16,18,43⟩,[506,507]⟩,⟨⟨31,40,51⟩,[746,747,748]⟩,⟨⟨32,18,51⟩,[749,750]⟩,⟨⟨33,1,51⟩,[]⟩,⟨⟨34,33,43⟩,[513,514,751]⟩,⟨⟨10,31,52⟩,[752]⟩,⟨⟨11,32,52⟩,[753]⟩,⟨⟨12,1,52⟩,[]⟩,⟨⟨21,31,59⟩,[754]⟩,⟨⟨22,13,59⟩,[755]⟩,⟨⟨23,54,35⟩,[756,756]⟩,⟨⟨17,62,37⟩,[757,758]⟩,⟨⟨36,66,45⟩,[759,760]⟩,⟨⟨48,35,34⟩,[458,459]⟩,⟨⟨48,29,34⟩,[648,649]⟩,⟨⟨42,54,43⟩,[579,650]⟩,⟨⟨26,48,43⟩,[651,609]⟩,⟨⟨30,35,2⟩,[308,56]⟩,⟨⟨40,48,51⟩,[761,762]⟩,⟨⟨41,44,51⟩,[763,308]⟩,⟨⟨28,48,43⟩,[582,579]⟩,⟨⟨29,44,43⟩,[583]⟩,⟨⟨18,48,51⟩,[764,765]⟩,⟨⟨17,44,51⟩,[766,308]⟩,⟨⟨42,35,37⟩,[579,580]⟩,⟨⟨28,48,37⟩,[582,579]⟩,⟨⟨29,44,37⟩,[583]⟩,⟨⟨37,42,45⟩,[767]⟩,⟨⟨38,28,45⟩,[768]⟩,⟨⟨39,29,45⟩,[769,770]⟩,⟨⟨26,48,37⟩,[651,609]⟩,⟨⟨18,48,45⟩,[771,772]⟩,⟨⟨17,44,45⟩,[773,308]⟩,⟨⟨48,54,28⟩,[458,774]⟩,⟨⟨40,57,45⟩,[775,769]⟩,⟨⟨41,58,45⟩,[776,56]⟩,⟨⟨27,63,2⟩,[380,56]⟩,⟨⟨17,48,46⟩,[777,308]⟩,⟨⟨18,44,46⟩,[778,779]⟩,⟨⟨33,48,54⟩,[780,781]⟩,⟨⟨33,44,54⟩,[780,781]⟩,⟨⟨0,49,69⟩,[782,783,496]⟩,⟨⟨2,1,68⟩,[]⟩,⟨⟨3,49,68⟩,[784]⟩,⟨⟨8,49,60⟩,[785,786,787]⟩,⟨⟨9,1,60⟩,[]⟩,⟨⟨23,35,37⟩,[609,589]⟩,⟨⟨15,50,46⟩,[541,542,788]⟩,⟨⟨16,18,46⟩,[544,545]⟩,⟨⟨37,31,45⟩,[789]⟩,⟨⟨38,13,45⟩,[790]⟩]
private def noPKData11 : Array Row := #[⟨⟨39,35,45⟩,[791,792]⟩,⟨⟨37,24,45⟩,[793]⟩,⟨⟨38,1,45⟩,[]⟩,⟨⟨40,48,45⟩,[794,791]⟩,⟨⟨41,44,45⟩,[795,308]⟩,⟨⟨42,29,37⟩,[617,618]⟩,⟨⟨48,35,28⟩,[458,459]⟩,⟨⟨48,29,28⟩,[648,649]⟩,⟨⟨42,54,37⟩,[579,650]⟩,⟨⟨8,23,62⟩,[796,797,798]⟩,⟨⟨9,1,62⟩,[]⟩,⟨⟨15,40,47⟩,[799,800,801]⟩,⟨⟨16,18,47⟩,[802,803]⟩,⟨⟨31,40,55⟩,[804,805,806]⟩,⟨⟨32,18,55⟩,[807,808]⟩,⟨⟨33,44,55⟩,[809,810]⟩,⟨⟨33,1,55⟩,[]⟩,⟨⟨34,33,47⟩,[811,812,813]⟩,⟨⟨10,31,56⟩,[814]⟩,⟨⟨11,32,56⟩,[815]⟩,⟨⟨12,1,56⟩,[]⟩,⟨⟨21,31,63⟩,[816]⟩,⟨⟨22,13,63⟩,[817]⟩,⟨⟨23,54,40⟩,[818,818]⟩,⟨⟨24,24,56⟩,[819]⟩,⟨⟨25,1,56⟩,[]⟩,⟨⟨15,50,49⟩,[661,662,820]⟩,⟨⟨16,1,49⟩,[]⟩,⟨⟨43,40,39⟩,[532,533,821]⟩,⟨⟨44,18,39⟩,[187,188]⟩,⟨⟨45,44,39⟩,[381]⟩,⟨⟨46,1,39⟩,[]⟩,⟨⟨43,33,39⟩,[358,359,822]⟩,⟨⟨46,48,39⟩,[380,308]⟩,⟨⟨47,48,39⟩,[382,383]⟩,⟨⟨34,50,47⟩,[823,824,825]⟩,⟨⟨35,1,47⟩,[]⟩,⟨⟨18,1,47⟩,[]⟩,⟨⟨17,39,47⟩,[826,594]⟩,⟨⟨23,35,22⟩,[609,589]⟩,⟨⟨29,1,22⟩,[]⟩,⟨⟨23,35,43⟩,[609,589]⟩,⟨⟨37,31,51⟩,[827]⟩,⟨⟨38,13,51⟩,[828]⟩,⟨⟨39,35,51⟩,[762,829]⟩,⟨⟨37,24,51⟩,[830]⟩,⟨⟨38,1,51⟩,[]⟩,⟨⟨42,29,43⟩,[617,618]⟩,⟨⟨15,40,52⟩,[435,436,831]⟩,⟨⟨16,18,52⟩,[438,439]⟩,⟨⟨31,40,59⟩,[832,833,834]⟩,⟨⟨32,18,59⟩,[835,836]⟩,⟨⟨33,44,59⟩,[837,838]⟩,⟨⟨26,64,37⟩,[839,609]⟩,⟨⟨27,65,2⟩,[840,308]⟩,⟨⟨18,67,45⟩,[841,772]⟩,⟨⟨17,67,45⟩,[842,308]⟩,⟨⟨46,48,51⟩,[380,308]⟩,⟨⟨45,44,51⟩,[381]⟩,⟨⟨47,48,51⟩,[382,383]⟩,⟨⟨28,48,51⟩,[843,844]⟩,⟨⟨29,44,51⟩,[845]⟩,⟨⟨26,48,51⟩,[846,847]⟩,⟨⟨43,50,45⟩,[532,533,848]⟩]
private def noPKData12 : Array Row := #[⟨⟨44,1,45⟩,[]⟩,⟨⟨45,1,45⟩,[]⟩,⟨⟨46,39,45⟩,[380,56]⟩,⟨⟨28,48,45⟩,[843,844]⟩,⟨⟨29,44,45⟩,[845]⟩,⟨⟨26,48,45⟩,[846,847]⟩,⟨⟨18,44,22⟩,[551,552]⟩,⟨⟨46,60,45⟩,[849,491]⟩,⟨⟨47,61,45⟩,[850,851]⟩,⟨⟨26,48,46⟩,[572,573]⟩,⟨⟨28,48,46⟩,[574,575]⟩,⟨⟨29,44,46⟩,[576]⟩,⟨⟨40,48,54⟩,[852,853]⟩,⟨⟨41,44,54⟩,[854,308]⟩,⟨⟨0,42,70⟩,[11,15,855]⟩,⟨⟨1,42,70⟩,[856,857]⟩,⟨⟨5,32,68⟩,[858,859]⟩,⟨⟨10,42,60⟩,[860]⟩,⟨⟨11,32,60⟩,[861]⟩,⟨⟨12,1,60⟩,[]⟩,⟨⟨23,54,46⟩,[573,573]⟩,⟨⟨43,40,45⟩,[532,533,862]⟩,⟨⟨44,18,45⟩,[187,188]⟩,⟨⟨45,44,45⟩,[381]⟩,⟨⟨46,1,45⟩,[]⟩,⟨⟨43,33,45⟩,[358,359,863]⟩,⟨⟨46,48,45⟩,[380,308]⟩,⟨⟨47,48,45⟩,[382,383]⟩,⟨⟨10,31,62⟩,[864]⟩,⟨⟨11,32,62⟩,[865]⟩,⟨⟨12,1,62⟩,[]⟩,⟨⟨21,31,66⟩,[866]⟩,⟨⟨22,13,66⟩,[867]⟩,⟨⟨23,35,47⟩,[868,869]⟩,⟨⟨24,24,62⟩,[870]⟩,⟨⟨25,1,62⟩,[]⟩,⟨⟨37,31,55⟩,[871]⟩,⟨⟨38,13,55⟩,[872]⟩,⟨⟨39,35,55⟩,[873,874]⟩,⟨⟨37,24,55⟩,[875]⟩,⟨⟨38,1,55⟩,[]⟩,⟨⟨40,48,55⟩,[876,873]⟩,⟨⟨41,44,55⟩,[877,308]⟩,⟨⟨24,42,62⟩,[878]⟩,⟨⟨25,28,62⟩,[879]⟩,⟨⟨42,29,47⟩,[880,881]⟩,⟨⟨15,40,56⟩,[624,625,882]⟩,⟨⟨16,18,56⟩,[627,628]⟩,⟨⟨31,40,63⟩,[883,884,885]⟩,⟨⟨32,18,63⟩,[886,887]⟩,⟨⟨33,44,63⟩,[888,889]⟩,⟨⟨34,33,56⟩,[643,644,890]⟩,⟨⟨23,54,49⟩,[756,756]⟩,⟨⟨48,35,39⟩,[458,459]⟩,⟨⟨48,29,39⟩,[648,649]⟩,⟨⟨24,31,62⟩,[891]⟩,⟨⟨25,13,62⟩,[892]⟩,⟨⟨42,54,47⟩,[893,894]⟩,⟨⟨26,48,47⟩,[895,868]⟩,⟨⟨43,40,51⟩,[532,533,896]⟩,⟨⟨44,18,51⟩,[187,188]⟩,⟨⟨46,1,51⟩,[]⟩,⟨⟨43,33,51⟩,[358,359,897]⟩,⟨⟨23,35,52⟩,[529,898]⟩]
private def noPKData13 : Array Row := #[⟨⟨37,31,59⟩,[899]⟩,⟨⟨38,13,59⟩,[900]⟩,⟨⟨39,35,59⟩,[901,902]⟩,⟨⟨37,24,59⟩,[903]⟩,⟨⟨38,1,59⟩,[]⟩,⟨⟨40,48,59⟩,[904,901]⟩,⟨⟨41,44,59⟩,[905,308]⟩,⟨⟨33,62,45⟩,[906,907]⟩,⟨⟨27,66,2⟩,[908,908]⟩,⟨⟨28,1,45⟩,[]⟩,⟨⟨26,1,45⟩,[]⟩,⟨⟨17,48,60⟩,[909,308]⟩,⟨⟨18,44,60⟩,[910,911]⟩,⟨⟨36,48,65⟩,[912,913]⟩,⟨⟨33,48,65⟩,[914,915]⟩,⟨⟨33,44,65⟩,[914,915]⟩,⟨⟨48,54,45⟩,[458,774]⟩,⟨⟨27,57,2⟩,[916,56]⟩,⟨⟨49,63,22⟩,[461,917]⟩,⟨⟨49,39,22⟩,[461,917]⟩,⟨⟨46,48,54⟩,[380,308]⟩,⟨⟨45,44,54⟩,[381]⟩,⟨⟨47,48,54⟩,[382,383]⟩,⟨⟨0,50,71⟩,[148,149,261]⟩,⟨⟨2,1,70⟩,[]⟩,⟨⟨3,50,70⟩,[918]⟩,⟨⟨6,41,68⟩,[919]⟩,⟨⟨7,18,68⟩,[920]⟩,⟨⟨15,50,60⟩,[503,504,921]⟩,⟨⟨16,18,60⟩,[506,507]⟩,⟨⟨48,35,45⟩,[458,459]⟩,⟨⟨48,29,45⟩,[648,649]⟩,⟨⟨15,40,62⟩,[541,542,922]⟩,⟨⟨16,18,62⟩,[544,545]⟩,⟨⟨31,40,66⟩,[923,924,925]⟩,⟨⟨32,18,66⟩,[926,927]⟩,⟨⟨33,44,66⟩,[928,929]⟩,⟨⟨33,1,66⟩,[]⟩,⟨⟨34,33,62⟩,[471,472,930]⟩,⟨⟨43,40,55⟩,[532,533,931]⟩,⟨⟨44,18,55⟩,[187,188]⟩,⟨⟨45,44,55⟩,[381]⟩,⟨⟨46,1,55⟩,[]⟩,⟨⟨43,33,55⟩,[358,359,932]⟩,⟨⟨46,48,55⟩,[380,308]⟩,⟨⟨47,48,55⟩,[382,383]⟩,⟨⟨34,50,62⟩,[933,934,935]⟩,⟨⟨35,1,62⟩,[]⟩,⟨⟨18,1,62⟩,[]⟩,⟨⟨17,39,62⟩,[936,56]⟩,⟨⟨23,35,56⟩,[719,720]⟩,⟨⟨37,31,63⟩,[937]⟩,⟨⟨38,13,63⟩,[938]⟩,⟨⟨39,35,63⟩,[939,940]⟩,⟨⟨37,24,63⟩,[941]⟩,⟨⟨38,1,63⟩,[]⟩,⟨⟨40,48,63⟩,[942,939]⟩,⟨⟨41,44,63⟩,[943,308]⟩,⟨⟨42,29,56⟩,[741,742]⟩,⟨⟨34,40,62⟩,[933,934,944]⟩,⟨⟨35,18,62⟩,[945,946]⟩,⟨⟨18,44,62⟩,[947,948]⟩,⟨⟨17,44,62⟩,[936,308]⟩,⟨⟨33,48,66⟩,[928,929]⟩]
private def noPKData14 : Array Row := #[⟨⟨48,35,51⟩,[458,459]⟩,⟨⟨48,29,51⟩,[648,649]⟩,⟨⟨33,1,39⟩,[]⟩,⟨⟨43,40,59⟩,[532,533,949]⟩,⟨⟨44,18,59⟩,[187,188]⟩,⟨⟨45,44,59⟩,[381]⟩,⟨⟨46,1,59⟩,[]⟩,⟨⟨43,33,59⟩,[358,359,950]⟩,⟨⟨46,48,59⟩,[380,308]⟩,⟨⟨47,48,59⟩,[382,383]⟩,⟨⟨40,64,45⟩,[951,791]⟩,⟨⟨41,65,45⟩,[952,308]⟩,⟨⟨27,67,2⟩,[56,308]⟩,⟨⟨26,48,60⟩,[651,609]⟩,⟨⟨28,48,60⟩,[582,579]⟩,⟨⟨29,44,60⟩,[583]⟩,⟨⟨18,48,65⟩,[953,954]⟩,⟨⟨17,44,65⟩,[955,308]⟩,⟨⟨40,48,65⟩,[956,957]⟩,⟨⟨41,44,65⟩,[958,308]⟩,⟨⟨27,60,2⟩,[849,491]⟩,⟨⟨51,1,22⟩,[]⟩,⟨⟨5,13,70⟩,[959,960]⟩,⟨⟨8,49,68⟩,[961,962,963]⟩,⟨⟨9,1,68⟩,[]⟩,⟨⟨23,54,60⟩,[609,609]⟩,⟨⟨23,35,62⟩,[573,656]⟩,⟨⟨37,31,66⟩,[964]⟩,⟨⟨38,13,66⟩,[965]⟩,⟨⟨39,35,66⟩,[966,967]⟩,⟨⟨37,24,66⟩,[968]⟩,⟨⟨38,1,66⟩,[]⟩,⟨⟨40,48,66⟩,[969,966]⟩,⟨⟨41,44,66⟩,[970,308]⟩,⟨⟨42,29,62⟩,[568,569]⟩,⟨⟨48,35,55⟩,[458,459]⟩,⟨⟨48,29,55⟩,[648,649]⟩,⟨⟨24,31,43⟩,[971]⟩,⟨⟨25,13,43⟩,[972]⟩,⟨⟨42,54,62⟩,[575,973]⟩,⟨⟨26,48,62⟩,[572,573]⟩,⟨⟨43,40,63⟩,[532,533,974]⟩,⟨⟨44,18,63⟩,[187,188]⟩,⟨⟨45,44,63⟩,[381]⟩,⟨⟨46,1,63⟩,[]⟩,⟨⟨43,33,63⟩,[358,359,975]⟩,⟨⟨46,48,63⟩,[380,308]⟩,⟨⟨47,48,63⟩,[382,383]⟩,⟨⟨42,35,62⟩,[575,976]⟩,⟨⟨21,24,51⟩,[977]⟩,⟨⟨22,1,51⟩,[]⟩,⟨⟨28,48,62⟩,[574,575]⟩,⟨⟨29,44,62⟩,[576]⟩,⟨⟨48,35,59⟩,[458,459]⟩,⟨⟨48,29,59⟩,[648,649]⟩,⟨⟨46,62,45⟩,[978,758]⟩,⟨⟨47,66,45⟩,[979,979]⟩,⟨⟨28,48,65⟩,[980,981]⟩,⟨⟨29,44,65⟩,[982]⟩,⟨⟨26,48,65⟩,[983,984]⟩,⟨⟨46,48,65⟩,[380,308]⟩,⟨⟨45,44,65⟩,[381]⟩,⟨⟨47,48,65⟩,[382,383]⟩,⟨⟨6,17,70⟩,[985]⟩]
private def noPKData15 : Array Row := #[⟨⟨7,18,70⟩,[986]⟩,⟨⟨10,42,68⟩,[987]⟩,⟨⟨11,32,68⟩,[988]⟩,⟨⟨12,1,68⟩,[]⟩,⟨⟨43,40,66⟩,[532,533,989]⟩,⟨⟨44,18,66⟩,[187,188]⟩,⟨⟨45,44,66⟩,[381]⟩,⟨⟨46,1,66⟩,[]⟩,⟨⟨43,33,66⟩,[358,359,990]⟩,⟨⟨46,48,66⟩,[380,308]⟩,⟨⟨47,48,66⟩,[382,383]⟩,⟨⟨34,40,43⟩,[480,481,991]⟩,⟨⟨35,18,43⟩,[483,484]⟩,⟨⟨17,44,43⟩,[669,308]⟩,⟨⟨48,35,63⟩,[458,459]⟩,⟨⟨48,29,63⟩,[648,649]⟩,⟨⟨17,1,43⟩,[]⟩,⟨⟨31,33,51⟩,[992,993,994]⟩,⟨⟨27,64,2⟩,[995,308]⟩,⟨⟨49,67,22⟩,[996,462]⟩,⟨⟨17,48,68⟩,[997,308]⟩,⟨⟨18,44,68⟩,[998,999]⟩,⟨⟨36,48,69⟩,[1000,1001]⟩,⟨⟨33,48,69⟩,[1002,1003]⟩,⟨⟨33,44,69⟩,[1002,1003]⟩,⟨⟨8,23,70⟩,[1004,1005,1006]⟩,⟨⟨9,1,70⟩,[]⟩,⟨⟨15,50,68⟩,[1007,1008,1009]⟩,⟨⟨16,18,68⟩,[1010,1011]⟩,⟨⟨48,35,66⟩,[458,459]⟩,⟨⟨48,29,66⟩,[648,649]⟩,⟨⟨42,35,43⟩,[579,580]⟩,⟨⟨37,42,51⟩,[1012]⟩,⟨⟨38,28,51⟩,[1013]⟩,⟨⟨39,29,51⟩,[1014,1015]⟩,⟨⟨27,62,2⟩,[978,758]⟩,⟨⟨50,1,22⟩,[]⟩,⟨⟨26,48,68⟩,[1016,1017]⟩,⟨⟨28,48,68⟩,[1018,1019]⟩,⟨⟨29,44,68⟩,[1020]⟩,⟨⟨18,48,69⟩,[1021,1022]⟩,⟨⟨17,44,69⟩,[1023,308]⟩,⟨⟨40,48,69⟩,[1024,1025]⟩,⟨⟨41,44,69⟩,[1026,308]⟩,⟨⟨10,31,70⟩,[1027]⟩,⟨⟨11,32,70⟩,[1028]⟩,⟨⟨12,1,70⟩,[]⟩,⟨⟨21,31,71⟩,[1029]⟩,⟨⟨22,13,71⟩,[1030]⟩,⟨⟨23,54,68⟩,[1017,1017]⟩,⟨⟨24,24,70⟩,[1031]⟩,⟨⟨25,1,70⟩,[]⟩,⟨⟨43,50,51⟩,[532,533,1032]⟩,⟨⟨44,1,51⟩,[]⟩,⟨⟨45,1,51⟩,[]⟩,⟨⟨46,39,51⟩,[380,56]⟩,⟨⟨33,48,71⟩,[1033,1034]⟩,⟨⟨33,44,71⟩,[1033,1034]⟩,⟨⟨17,48,70⟩,[1035,308]⟩,⟨⟨18,44,70⟩,[1036,1037]⟩,⟨⟨36,48,71⟩,[1038,1039]⟩,⟨⟨28,48,69⟩,[980,981]⟩,⟨⟨29,44,69⟩,[982]⟩,⟨⟨26,48,69⟩,[983,984]⟩]
private def noPKData16 : Array Row := #[⟨⟨46,48,69⟩,[380,308]⟩,⟨⟨45,44,69⟩,[381]⟩,⟨⟨47,48,69⟩,[382,383]⟩,⟨⟨15,40,70⟩,[503,504,1040]⟩,⟨⟨16,18,70⟩,[506,507]⟩,⟨⟨31,40,71⟩,[1041,1042,1043]⟩,⟨⟨32,18,71⟩,[1044,1045]⟩,⟨⟨34,33,70⟩,[513,514,1046]⟩,⟨⟨48,54,51⟩,[458,774]⟩,⟨⟨40,48,71⟩,[1047,1048]⟩,⟨⟨41,44,71⟩,[1049,308]⟩,⟨⟨26,48,70⟩,[651,609]⟩,⟨⟨28,48,70⟩,[582,579]⟩,⟨⟨29,44,70⟩,[583]⟩,⟨⟨18,48,71⟩,[1050,1051]⟩,⟨⟨17,44,71⟩,[1052,308]⟩,⟨⟨23,35,70⟩,[609,589]⟩,⟨⟨37,31,71⟩,[1053]⟩,⟨⟨38,13,71⟩,[1054]⟩,⟨⟨39,35,71⟩,[1048,1055]⟩,⟨⟨37,24,71⟩,[1056]⟩,⟨⟨38,1,71⟩,[]⟩,⟨⟨42,29,70⟩,[617,618]⟩,⟨⟨46,48,71⟩,[380,308]⟩,⟨⟨45,44,71⟩,[381]⟩,⟨⟨47,48,71⟩,[382,383]⟩,⟨⟨28,48,71⟩,[843,844]⟩,⟨⟨29,44,71⟩,[845]⟩,⟨⟨26,48,71⟩,[846,847]⟩,⟨⟨43,40,71⟩,[532,533,1057]⟩,⟨⟨44,18,71⟩,[187,188]⟩,⟨⟨46,1,71⟩,[]⟩,⟨⟨43,33,71⟩,[358,359,1058]⟩,⟨⟨48,35,71⟩,[458,459]⟩,⟨⟨48,29,71⟩,[648,649]⟩]

def noPKRows : Rows := ⟨1059,#[noPKData0,noPKData1,noPKData2,noPKData3,noPKData4,noPKData5,noPKData6,noPKData7,noPKData8,noPKData9,noPKData10,noPKData11,noPKData12,noPKData13,noPKData14,noPKData15,noPKData16]⟩

private theorem noPKSlice0 :
    (List.range' 0 24).all (prunedRow safe target model noPKRows)=true := by decide

private theorem noPKSlice1 :
    (List.range' 24 24).all (prunedRow safe target model noPKRows)=true := by decide

private theorem noPKSlice2 :
    (List.range' 48 24).all (prunedRow safe target model noPKRows)=true := by decide

private theorem noPKSlice3 :
    (List.range' 72 24).all (prunedRow safe target model noPKRows)=true := by decide

private theorem noPKSlice4 :
    (List.range' 96 24).all (prunedRow safe target model noPKRows)=true := by decide

private theorem noPKSlice5 :
    (List.range' 120 24).all (prunedRow safe target model noPKRows)=true := by decide

private theorem noPKSlice6 :
    (List.range' 144 24).all (prunedRow safe target model noPKRows)=true := by decide

private theorem noPKSlice7 :
    (List.range' 168 24).all (prunedRow safe target model noPKRows)=true := by decide

private theorem noPKSlice8 :
    (List.range' 192 24).all (prunedRow safe target model noPKRows)=true := by decide

private theorem noPKSlice9 :
    (List.range' 216 24).all (prunedRow safe target model noPKRows)=true := by decide

private theorem noPKSlice10 :
    (List.range' 240 24).all (prunedRow safe target model noPKRows)=true := by decide

private theorem noPKSlice11 :
    (List.range' 264 24).all (prunedRow safe target model noPKRows)=true := by decide

private theorem noPKSlice12 :
    (List.range' 288 24).all (prunedRow safe target model noPKRows)=true := by decide

private theorem noPKSlice13 :
    (List.range' 312 24).all (prunedRow safe target model noPKRows)=true := by decide

private theorem noPKSlice14 :
    (List.range' 336 24).all (prunedRow safe target model noPKRows)=true := by decide

private theorem noPKSlice15 :
    (List.range' 360 24).all (prunedRow safe target model noPKRows)=true := by decide

private theorem noPKSlice16 :
    (List.range' 384 24).all (prunedRow safe target model noPKRows)=true := by decide

private theorem noPKSlice17 :
    (List.range' 408 24).all (prunedRow safe target model noPKRows)=true := by decide

private theorem noPKSlice18 :
    (List.range' 432 24).all (prunedRow safe target model noPKRows)=true := by decide

private theorem noPKSlice19 :
    (List.range' 456 24).all (prunedRow safe target model noPKRows)=true := by decide

private theorem noPKSlice20 :
    (List.range' 480 24).all (prunedRow safe target model noPKRows)=true := by decide

private theorem noPKSlice21 :
    (List.range' 504 24).all (prunedRow safe target model noPKRows)=true := by decide

private theorem noPKSlice22 :
    (List.range' 528 24).all (prunedRow safe target model noPKRows)=true := by decide

private theorem noPKSlice23 :
    (List.range' 552 24).all (prunedRow safe target model noPKRows)=true := by decide

private theorem noPKSlice24 :
    (List.range' 576 24).all (prunedRow safe target model noPKRows)=true := by decide

private theorem noPKSlice25 :
    (List.range' 600 24).all (prunedRow safe target model noPKRows)=true := by decide

private theorem noPKSlice26 :
    (List.range' 624 24).all (prunedRow safe target model noPKRows)=true := by decide

private theorem noPKSlice27 :
    (List.range' 648 24).all (prunedRow safe target model noPKRows)=true := by decide

private theorem noPKSlice28 :
    (List.range' 672 24).all (prunedRow safe target model noPKRows)=true := by decide

private theorem noPKSlice29 :
    (List.range' 696 24).all (prunedRow safe target model noPKRows)=true := by decide

private theorem noPKSlice30 :
    (List.range' 720 24).all (prunedRow safe target model noPKRows)=true := by decide

private theorem noPKSlice31 :
    (List.range' 744 24).all (prunedRow safe target model noPKRows)=true := by decide

private theorem noPKSlice32 :
    (List.range' 768 24).all (prunedRow safe target model noPKRows)=true := by decide

private theorem noPKSlice33 :
    (List.range' 792 24).all (prunedRow safe target model noPKRows)=true := by decide

private theorem noPKSlice34 :
    (List.range' 816 24).all (prunedRow safe target model noPKRows)=true := by decide

private theorem noPKSlice35 :
    (List.range' 840 24).all (prunedRow safe target model noPKRows)=true := by decide

private theorem noPKSlice36 :
    (List.range' 864 24).all (prunedRow safe target model noPKRows)=true := by decide

private theorem noPKSlice37 :
    (List.range' 888 24).all (prunedRow safe target model noPKRows)=true := by decide

private theorem noPKSlice38 :
    (List.range' 912 24).all (prunedRow safe target model noPKRows)=true := by decide

private theorem noPKSlice39 :
    (List.range' 936 24).all (prunedRow safe target model noPKRows)=true := by decide

private theorem noPKSlice40 :
    (List.range' 960 24).all (prunedRow safe target model noPKRows)=true := by decide

private theorem noPKSlice41 :
    (List.range' 984 24).all (prunedRow safe target model noPKRows)=true := by decide

private theorem noPKSlice42 :
    (List.range' 1008 24).all (prunedRow safe target model noPKRows)=true := by decide

private theorem noPKSlice43 :
    (List.range' 1032 24).all (prunedRow safe target model noPKRows)=true := by decide

private theorem noPKSlice44 :
    (List.range' 1056 3).all (prunedRow safe target model noPKRows)=true := by decide

private theorem noPKJoin0_2 : (List.range' 0 48).all (prunedRow safe target model noPKRows)=true := @mergeChecks (prunedRow safe target model noPKRows) 0 24 24 noPKSlice0 noPKSlice1

private theorem noPKJoin3_5 : (List.range' 72 48).all (prunedRow safe target model noPKRows)=true := @mergeChecks (prunedRow safe target model noPKRows) 72 24 24 noPKSlice3 noPKSlice4

private theorem noPKJoin2_5 : (List.range' 48 72).all (prunedRow safe target model noPKRows)=true := @mergeChecks (prunedRow safe target model noPKRows) 48 24 48 noPKSlice2 noPKJoin3_5

private theorem noPKJoin0_5 : (List.range' 0 120).all (prunedRow safe target model noPKRows)=true := @mergeChecks (prunedRow safe target model noPKRows) 0 48 72 noPKJoin0_2 noPKJoin2_5

private theorem noPKJoin6_8 : (List.range' 144 48).all (prunedRow safe target model noPKRows)=true := @mergeChecks (prunedRow safe target model noPKRows) 144 24 24 noPKSlice6 noPKSlice7

private theorem noPKJoin5_8 : (List.range' 120 72).all (prunedRow safe target model noPKRows)=true := @mergeChecks (prunedRow safe target model noPKRows) 120 24 48 noPKSlice5 noPKJoin6_8

private theorem noPKJoin9_11 : (List.range' 216 48).all (prunedRow safe target model noPKRows)=true := @mergeChecks (prunedRow safe target model noPKRows) 216 24 24 noPKSlice9 noPKSlice10

private theorem noPKJoin8_11 : (List.range' 192 72).all (prunedRow safe target model noPKRows)=true := @mergeChecks (prunedRow safe target model noPKRows) 192 24 48 noPKSlice8 noPKJoin9_11

private theorem noPKJoin5_11 : (List.range' 120 144).all (prunedRow safe target model noPKRows)=true := @mergeChecks (prunedRow safe target model noPKRows) 120 72 72 noPKJoin5_8 noPKJoin8_11

private theorem noPKJoin0_11 : (List.range' 0 264).all (prunedRow safe target model noPKRows)=true := @mergeChecks (prunedRow safe target model noPKRows) 0 120 144 noPKJoin0_5 noPKJoin5_11

private theorem noPKJoin11_13 : (List.range' 264 48).all (prunedRow safe target model noPKRows)=true := @mergeChecks (prunedRow safe target model noPKRows) 264 24 24 noPKSlice11 noPKSlice12

private theorem noPKJoin14_16 : (List.range' 336 48).all (prunedRow safe target model noPKRows)=true := @mergeChecks (prunedRow safe target model noPKRows) 336 24 24 noPKSlice14 noPKSlice15

private theorem noPKJoin13_16 : (List.range' 312 72).all (prunedRow safe target model noPKRows)=true := @mergeChecks (prunedRow safe target model noPKRows) 312 24 48 noPKSlice13 noPKJoin14_16

private theorem noPKJoin11_16 : (List.range' 264 120).all (prunedRow safe target model noPKRows)=true := @mergeChecks (prunedRow safe target model noPKRows) 264 48 72 noPKJoin11_13 noPKJoin13_16

private theorem noPKJoin17_19 : (List.range' 408 48).all (prunedRow safe target model noPKRows)=true := @mergeChecks (prunedRow safe target model noPKRows) 408 24 24 noPKSlice17 noPKSlice18

private theorem noPKJoin16_19 : (List.range' 384 72).all (prunedRow safe target model noPKRows)=true := @mergeChecks (prunedRow safe target model noPKRows) 384 24 48 noPKSlice16 noPKJoin17_19

private theorem noPKJoin20_22 : (List.range' 480 48).all (prunedRow safe target model noPKRows)=true := @mergeChecks (prunedRow safe target model noPKRows) 480 24 24 noPKSlice20 noPKSlice21

private theorem noPKJoin19_22 : (List.range' 456 72).all (prunedRow safe target model noPKRows)=true := @mergeChecks (prunedRow safe target model noPKRows) 456 24 48 noPKSlice19 noPKJoin20_22

private theorem noPKJoin16_22 : (List.range' 384 144).all (prunedRow safe target model noPKRows)=true := @mergeChecks (prunedRow safe target model noPKRows) 384 72 72 noPKJoin16_19 noPKJoin19_22

private theorem noPKJoin11_22 : (List.range' 264 264).all (prunedRow safe target model noPKRows)=true := @mergeChecks (prunedRow safe target model noPKRows) 264 120 144 noPKJoin11_16 noPKJoin16_22

private theorem noPKJoin0_22 : (List.range' 0 528).all (prunedRow safe target model noPKRows)=true := @mergeChecks (prunedRow safe target model noPKRows) 0 264 264 noPKJoin0_11 noPKJoin11_22

private theorem noPKJoin22_24 : (List.range' 528 48).all (prunedRow safe target model noPKRows)=true := @mergeChecks (prunedRow safe target model noPKRows) 528 24 24 noPKSlice22 noPKSlice23

private theorem noPKJoin25_27 : (List.range' 600 48).all (prunedRow safe target model noPKRows)=true := @mergeChecks (prunedRow safe target model noPKRows) 600 24 24 noPKSlice25 noPKSlice26

private theorem noPKJoin24_27 : (List.range' 576 72).all (prunedRow safe target model noPKRows)=true := @mergeChecks (prunedRow safe target model noPKRows) 576 24 48 noPKSlice24 noPKJoin25_27

private theorem noPKJoin22_27 : (List.range' 528 120).all (prunedRow safe target model noPKRows)=true := @mergeChecks (prunedRow safe target model noPKRows) 528 48 72 noPKJoin22_24 noPKJoin24_27

private theorem noPKJoin28_30 : (List.range' 672 48).all (prunedRow safe target model noPKRows)=true := @mergeChecks (prunedRow safe target model noPKRows) 672 24 24 noPKSlice28 noPKSlice29

private theorem noPKJoin27_30 : (List.range' 648 72).all (prunedRow safe target model noPKRows)=true := @mergeChecks (prunedRow safe target model noPKRows) 648 24 48 noPKSlice27 noPKJoin28_30

private theorem noPKJoin31_33 : (List.range' 744 48).all (prunedRow safe target model noPKRows)=true := @mergeChecks (prunedRow safe target model noPKRows) 744 24 24 noPKSlice31 noPKSlice32

private theorem noPKJoin30_33 : (List.range' 720 72).all (prunedRow safe target model noPKRows)=true := @mergeChecks (prunedRow safe target model noPKRows) 720 24 48 noPKSlice30 noPKJoin31_33

private theorem noPKJoin27_33 : (List.range' 648 144).all (prunedRow safe target model noPKRows)=true := @mergeChecks (prunedRow safe target model noPKRows) 648 72 72 noPKJoin27_30 noPKJoin30_33

private theorem noPKJoin22_33 : (List.range' 528 264).all (prunedRow safe target model noPKRows)=true := @mergeChecks (prunedRow safe target model noPKRows) 528 120 144 noPKJoin22_27 noPKJoin27_33

private theorem noPKJoin34_36 : (List.range' 816 48).all (prunedRow safe target model noPKRows)=true := @mergeChecks (prunedRow safe target model noPKRows) 816 24 24 noPKSlice34 noPKSlice35

private theorem noPKJoin33_36 : (List.range' 792 72).all (prunedRow safe target model noPKRows)=true := @mergeChecks (prunedRow safe target model noPKRows) 792 24 48 noPKSlice33 noPKJoin34_36

private theorem noPKJoin37_39 : (List.range' 888 48).all (prunedRow safe target model noPKRows)=true := @mergeChecks (prunedRow safe target model noPKRows) 888 24 24 noPKSlice37 noPKSlice38

private theorem noPKJoin36_39 : (List.range' 864 72).all (prunedRow safe target model noPKRows)=true := @mergeChecks (prunedRow safe target model noPKRows) 864 24 48 noPKSlice36 noPKJoin37_39

private theorem noPKJoin33_39 : (List.range' 792 144).all (prunedRow safe target model noPKRows)=true := @mergeChecks (prunedRow safe target model noPKRows) 792 72 72 noPKJoin33_36 noPKJoin36_39

private theorem noPKJoin40_42 : (List.range' 960 48).all (prunedRow safe target model noPKRows)=true := @mergeChecks (prunedRow safe target model noPKRows) 960 24 24 noPKSlice40 noPKSlice41

private theorem noPKJoin39_42 : (List.range' 936 72).all (prunedRow safe target model noPKRows)=true := @mergeChecks (prunedRow safe target model noPKRows) 936 24 48 noPKSlice39 noPKJoin40_42

private theorem noPKJoin43_45 : (List.range' 1032 27).all (prunedRow safe target model noPKRows)=true := @mergeChecks (prunedRow safe target model noPKRows) 1032 24 3 noPKSlice43 noPKSlice44

private theorem noPKJoin42_45 : (List.range' 1008 51).all (prunedRow safe target model noPKRows)=true := @mergeChecks (prunedRow safe target model noPKRows) 1008 24 27 noPKSlice42 noPKJoin43_45

private theorem noPKJoin39_45 : (List.range' 936 123).all (prunedRow safe target model noPKRows)=true := @mergeChecks (prunedRow safe target model noPKRows) 936 72 51 noPKJoin39_42 noPKJoin42_45

private theorem noPKJoin33_45 : (List.range' 792 267).all (prunedRow safe target model noPKRows)=true := @mergeChecks (prunedRow safe target model noPKRows) 792 144 123 noPKJoin33_39 noPKJoin39_45

private theorem noPKJoin22_45 : (List.range' 528 531).all (prunedRow safe target model noPKRows)=true := @mergeChecks (prunedRow safe target model noPKRows) 528 264 267 noPKJoin22_33 noPKJoin33_45

private theorem noPKJoin0_45 : (List.range' 0 1059).all (prunedRow safe target model noPKRows)=true := @mergeChecks (prunedRow safe target model noPKRows) 0 528 531 noPKJoin0_22 noPKJoin22_45

private theorem noPKChecked : (List.range noPKRows.size).all (prunedRow safe target model noPKRows)=true := by
  rw [List.range_eq_range']
  exact noPKJoin0_45

def roots : List Nat := [0,1,2]
private theorem rootsChecked : zipped noPKRows model.entries roots (start target)=true := by decide
private theorem sink (b : Nat) (H : b∈[0,1,2]) : safe.next 1 b=1 := by
  simp at H
  rcases H with rfl|rfl|rfl <;> rfl
theorem noMarginalOutput {s t : Nat} {pre ins outs after : List Nat}
    (entry : (s,pre)∈model.entries) (path : Follows model s ins outs t)
    (exit : model.exits.getD t none=some after)
    (alpha : ∀ b∈ins,b∈[0,1,2]) (root : safe.accept (safe.read 0 ins)=true) :
    target.accept (target.read 0 (pre++outs++after))=false :=
  prunedModelExclusion (by unfold prunedCheck; rw [rootsChecked,noPKChecked]; rfl) sink rfl
    entry path exit alpha root
theorem padRoot : target.next 0 0=0 := by decide
theorem padEnd : (List.range targetSize).all
    (fun q => !target.accept q || target.accept (target.next q 0))=true := by decide
theorem targetOutside {q : Nat} (H : ¬q<targetSize) : target.accept q=false := packedReject H
#print axioms noMarginalOutput
end BB6.F368.RightMarginalCertificate
