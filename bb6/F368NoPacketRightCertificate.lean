import F368CompactProduct
import F368FatalProductCertificate

namespace BB6.F368.NoPacketRightCertificate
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

private def targetBlock0 : Array (Array Nat) := #[#[0,1,12],#[2,12,12],#[12,3,12],#[12,4,12],#[12,5,12],#[6,12,12],#[12,7,12],#[8,12,12],#[12,9,12],#[12,12,10],#[12,11,12],#[11,11,12],#[12,12,12]]
private def targetAccept0 : Array Bool := #[false,false,false,false,false,false,false,false,false,false,false,true,false]
def target : CompactDFA := pack 13 #[targetBlock0] #[targetAccept0]
private def noPKData0 : Array Row := #[⟨⟨0,0,0⟩,[3,4,5]⟩,⟨⟨1,0,0⟩,[6,7]⟩,⟨⟨2,0,0⟩,[8]⟩,⟨⟨0,1,0⟩,[]⟩,⟨⟨1,1,0⟩,[]⟩,⟨⟨0,2,1⟩,[9,10,11]⟩,⟨⟨2,1,0⟩,[]⟩,⟨⟨3,2,0⟩,[12]⟩,⟨⟨4,2,0⟩,[13,14]⟩,⟨⟨0,3,2⟩,[11,15,16]⟩,⟨⟨1,3,2⟩,[17,18]⟩,⟨⟨0,1,12⟩,[]⟩,⟨⟨5,1,0⟩,[]⟩,⟨⟨6,3,0⟩,[19]⟩,⟨⟨7,1,0⟩,[]⟩,⟨⟨1,1,12⟩,[]⟩,⟨⟨0,4,3⟩,[20,21,22]⟩,⟨⟨2,1,2⟩,[]⟩,⟨⟨3,4,2⟩,[23]⟩,⟨⟨8,4,0⟩,[24,25,26]⟩,⟨⟨0,5,12⟩,[11,15,27]⟩,⟨⟨1,5,12⟩,[28,29]⟩,⟨⟨0,6,4⟩,[30,31,32]⟩,⟨⟨5,6,2⟩,[33,34]⟩,⟨⟨10,5,0⟩,[35]⟩,⟨⟨11,6,0⟩,[36]⟩,⟨⟨12,7,0⟩,[37,38]⟩,⟨⟨0,8,12⟩,[39,40,41]⟩,⟨⟨2,1,12⟩,[]⟩,⟨⟨3,8,12⟩,[42]⟩,⟨⟨0,9,12⟩,[11,15,43]⟩,⟨⟨1,9,12⟩,[28,44]⟩,⟨⟨0,10,5⟩,[45,46,11]⟩,⟨⟨6,9,2⟩,[47]⟩,⟨⟨7,10,2⟩,[48]⟩,⟨⟨15,8,0⟩,[49,50,51]⟩,⟨⟨16,10,0⟩,[52,53]⟩,⟨⟨17,11,0⟩,[54,55]⟩,⟨⟨18,1,0⟩,[]⟩,⟨⟨0,12,12⟩,[11,15,56]⟩,⟨⟨1,12,12⟩,[28,57]⟩,⟨⟨0,13,12⟩,[58,59,60]⟩,⟨⟨5,13,12⟩,[61,62]⟩,⟨⟨0,14,12⟩,[63,64,65]⟩,⟨⟨3,14,12⟩,[66]⟩,⟨⟨0,15,6⟩,[11,15,67]⟩,⟨⟨1,15,6⟩,[68,69]⟩,⟨⟨8,14,2⟩,[70,71,72]⟩,⟨⟨9,1,2⟩,[]⟩,⟨⟨21,12,3⟩,[73]⟩,⟨⟨22,13,3⟩,[74]⟩,⟨⟨23,1,0⟩,[]⟩,⟨⟨24,15,2⟩,[75]⟩,⟨⟨25,1,2⟩,[]⟩,⟨⟨26,1,0⟩,[]⟩,⟨⟨27,1,12⟩,[]⟩,⟨⟨0,16,12⟩,[76,77,41]⟩,⟨⟨3,16,12⟩,[42]⟩,⟨⟨0,17,12⟩,[11,15,78]⟩,⟨⟨1,17,12⟩,[28,79]⟩,⟨⟨0,18,12⟩,[80,81,11]⟩,⟨⟨6,17,12⟩,[82]⟩,⟨⟨7,18,12⟩,[83]⟩,⟨⟨0,19,12⟩,[11,15,84]⟩]
private def noPKData1 : Array Row := #[⟨⟨1,19,12⟩,[28,85]⟩,⟨⟨0,20,12⟩,[11,15,86]⟩,⟨⟨5,20,12⟩,[87,88]⟩,⟨⟨0,21,7⟩,[89,90,91]⟩,⟨⟨2,1,6⟩,[]⟩,⟨⟨3,21,6⟩,[92]⟩,⟨⟨10,19,2⟩,[93]⟩,⟨⟨11,20,2⟩,[94]⟩,⟨⟨12,1,2⟩,[]⟩,⟨⟨31,16,3⟩,[95,96,97]⟩,⟨⟨32,18,3⟩,[98,99]⟩,⟨⟨34,21,2⟩,[100,101,102]⟩,⟨⟨0,22,12⟩,[11,15,103]⟩,⟨⟨1,22,12⟩,[28,104]⟩,⟨⟨0,23,12⟩,[105,106,107]⟩,⟨⟨3,23,12⟩,[108]⟩,⟨⟨0,24,12⟩,[11,15,109]⟩,⟨⟨1,24,12⟩,[28,110]⟩,⟨⟨8,23,12⟩,[111,112,113]⟩,⟨⟨9,1,12⟩,[]⟩,⟨⟨0,25,12⟩,[114,115,11]⟩,⟨⟨3,25,12⟩,[116]⟩,⟨⟨0,26,12⟩,[117,118,11]⟩,⟨⟨6,1,12⟩,[]⟩,⟨⟨7,26,12⟩,[83]⟩,⟨⟨0,27,8⟩,[11,15,119]⟩,⟨⟨1,27,8⟩,[120,121]⟩,⟨⟨0,28,12⟩,[122,123,11]⟩,⟨⟨5,28,6⟩,[124,125]⟩,⟨⟨15,25,2⟩,[126,127,128]⟩,⟨⟨16,26,2⟩,[129,130]⟩,⟨⟨37,22,3⟩,[131]⟩,⟨⟨38,13,3⟩,[132]⟩,⟨⟨39,1,3⟩,[]⟩,⟨⟨37,24,3⟩,[133]⟩,⟨⟨38,1,3⟩,[]⟩,⟨⟨24,27,12⟩,[134]⟩,⟨⟨25,28,12⟩,[135]⟩,⟨⟨42,29,2⟩,[136,137]⟩,⟨⟨0,30,12⟩,[105,106,41]⟩,⟨⟨3,30,12⟩,[42]⟩,⟨⟨0,31,12⟩,[11,15,138]⟩,⟨⟨1,31,12⟩,[28,139]⟩,⟨⟨0,32,12⟩,[140,141,60]⟩,⟨⟨5,32,12⟩,[142,62]⟩,⟨⟨0,33,12⟩,[143,144,91]⟩,⟨⟨3,33,12⟩,[145]⟩,⟨⟨10,31,12⟩,[146]⟩,⟨⟨11,32,12⟩,[147]⟩,⟨⟨12,1,12⟩,[]⟩,⟨⟨0,34,12⟩,[11,15,148]⟩,⟨⟨1,34,12⟩,[28,149]⟩,⟨⟨5,1,12⟩,[]⟩,⟨⟨0,36,12⟩,[11,15,150]⟩,⟨⟨1,36,12⟩,[28,151]⟩,⟨⟨0,37,9⟩,[105,106,41]⟩,⟨⟨2,1,8⟩,[]⟩,⟨⟨3,37,8⟩,[152]⟩,⟨⟨0,38,12⟩,[11,15,153]⟩,⟨⟨1,38,12⟩,[28,154]⟩,⟨⟨6,38,6⟩,[155]⟩,⟨⟨7,1,6⟩,[]⟩,⟨⟨21,34,12⟩,[156]⟩,⟨⟨22,1,12⟩,[]⟩]
private def noPKData2 : Array Row := #[⟨⟨23,35,2⟩,[157,158]⟩,⟨⟨24,36,12⟩,[159]⟩,⟨⟨25,1,12⟩,[]⟩,⟨⟨43,30,3⟩,[160,161,162]⟩,⟨⟨44,18,3⟩,[163,164]⟩,⟨⟨43,33,3⟩,[165,166,167]⟩,⟨⟨34,37,12⟩,[168,169,170]⟩,⟨⟨35,1,12⟩,[]⟩,⟨⟨18,1,12⟩,[]⟩,⟨⟨17,39,12⟩,[171,55]⟩,⟨⟨0,40,12⟩,[105,106,41]⟩,⟨⟨3,40,12⟩,[42]⟩,⟨⟨0,41,12⟩,[11,15,172]⟩,⟨⟨1,41,12⟩,[28,173]⟩,⟨⟨6,41,12⟩,[174]⟩,⟨⟨0,42,12⟩,[11,15,175]⟩,⟨⟨1,42,12⟩,[28,176]⟩,⟨⟨5,28,12⟩,[177,178]⟩,⟨⟨15,40,12⟩,[179,180,181]⟩,⟨⟨16,18,12⟩,[182,130]⟩,⟨⟨0,43,12⟩,[183,184,11]⟩,⟨⟨3,43,12⟩,[116]⟩,⟨⟨0,45,12⟩,[185,186,11]⟩,⟨⟨3,45,12⟩,[116]⟩,⟨⟨5,13,8⟩,[187,188]⟩,⟨⟨0,47,12⟩,[143,144,91]⟩,⟨⟨3,47,12⟩,[145]⟩,⟨⟨8,47,6⟩,[165,166,189]⟩,⟨⟨31,43,12⟩,[190,191,192]⟩,⟨⟨33,44,12⟩,[193,194]⟩,⟨⟨33,1,12⟩,[]⟩,⟨⟨34,45,12⟩,[195,130,196]⟩,⟨⟨10,31,6⟩,[197]⟩,⟨⟨11,13,6⟩,[198]⟩,⟨⟨48,1,3⟩,[]⟩,⟨⟨13,24,12⟩,[199]⟩,⟨⟨14,1,12⟩,[]⟩,⟨⟨10,42,6⟩,[200]⟩,⟨⟨11,28,6⟩,[201]⟩,⟨⟨48,29,3⟩,[202,203]⟩,⟨⟨24,31,12⟩,[204]⟩,⟨⟨25,13,12⟩,[205]⟩,⟨⟨42,46,12⟩,[206,207]⟩,⟨⟨26,48,12⟩,[208,157]⟩,⟨⟨0,49,12⟩,[143,144,107]⟩,⟨⟨3,49,12⟩,[108]⟩,⟨⟨8,49,12⟩,[209,112,113]⟩,⟨⟨0,50,12⟩,[105,106,41]⟩,⟨⟨3,50,12⟩,[42]⟩,⟨⟨6,38,12⟩,[210]⟩,⟨⟨7,1,12⟩,[]⟩,⟨⟨21,31,12⟩,[211]⟩,⟨⟨22,13,12⟩,[212]⟩,⟨⟨23,35,12⟩,[157,158]⟩,⟨⟨24,24,12⟩,[213]⟩,⟨⟨0,51,12⟩,[11,15,214]⟩,⟨⟨1,51,12⟩,[28,215]⟩,⟨⟨0,52,12⟩,[11,15,216]⟩,⟨⟨1,52,12⟩,[28,217]⟩,⟨⟨6,17,8⟩,[218]⟩,⟨⟨7,18,8⟩,[219]⟩,⟨⟨12,1,6⟩,[]⟩,⟨⟨37,51,12⟩,[220]⟩,⟨⟨38,1,12⟩,[]⟩]
private def noPKData3 : Array Row := #[⟨⟨39,1,12⟩,[]⟩,⟨⟨40,48,12⟩,[221,222]⟩,⟨⟨41,44,12⟩,[223,224]⟩,⟨⟨24,52,12⟩,[225]⟩,⟨⟨42,1,12⟩,[]⟩,⟨⟨15,40,6⟩,[226,227,228]⟩,⟨⟨16,18,6⟩,[229,230]⟩,⟨⟨19,33,12⟩,[231,232,233]⟩,⟨⟨15,50,6⟩,[226,227,234]⟩,⟨⟨16,1,6⟩,[]⟩,⟨⟨17,1,6⟩,[]⟩,⟨⟨18,39,6⟩,[235,236]⟩,⟨⟨34,40,12⟩,[168,169,237]⟩,⟨⟨35,18,12⟩,[238,127]⟩,⟨⟨18,53,12⟩,[239,240]⟩,⟨⟨17,44,12⟩,[171,224]⟩,⟨⟨33,48,12⟩,[193,194]⟩,⟨⟨10,42,12⟩,[241]⟩,⟨⟨8,47,12⟩,[209,242,113]⟩,⟨⟨31,40,12⟩,[243,244,245]⟩,⟨⟨32,18,12⟩,[246,191]⟩,⟨⟨34,33,12⟩,[247,101,248]⟩,⟨⟨0,55,12⟩,[11,15,11]⟩,⟨⟨3,55,12⟩,[116]⟩,⟨⟨0,56,12⟩,[11,15,11]⟩,⟨⟨3,56,12⟩,[116]⟩,⟨⟨8,23,8⟩,[249,250,251]⟩,⟨⟨9,1,8⟩,[]⟩,⟨⟨43,55,12⟩,[252,253,254]⟩,⟨⟨46,48,12⟩,[255,224]⟩,⟨⟨45,44,12⟩,[256]⟩,⟨⟨47,48,12⟩,[257,258]⟩,⟨⟨27,44,12⟩,[255,224]⟩,⟨⟨34,56,12⟩,[259,130,260]⟩,⟨⟨21,31,9⟩,[261]⟩,⟨⟨22,13,9⟩,[262]⟩,⟨⟨23,35,6⟩,[263,264]⟩,⟨⟨24,24,8⟩,[265]⟩,⟨⟨25,1,8⟩,[]⟩,⟨⟨13,42,12⟩,[266]⟩,⟨⟨14,28,12⟩,[267]⟩,⟨⟨30,29,12⟩,[55,268]⟩,⟨⟨23,54,6⟩,[263,263]⟩,⟨⟨28,48,6⟩,[269,270]⟩,⟨⟨29,1,6⟩,[]⟩,⟨⟨42,35,12⟩,[271,272]⟩,⟨⟨21,24,12⟩,[273]⟩,⟨⟨28,57,12⟩,[274,136]⟩,⟨⟨29,58,12⟩,[275]⟩,⟨⟨15,50,12⟩,[179,180,276]⟩,⟨⟨11,28,12⟩,[277]⟩,⟨⟨37,31,12⟩,[278]⟩,⟨⟨38,13,12⟩,[279]⟩,⟨⟨39,35,12⟩,[222,280]⟩,⟨⟨37,24,12⟩,[281]⟩,⟨⟨24,42,12⟩,[282]⟩,⟨⟨42,29,12⟩,[136,137]⟩,⟨⟨10,31,8⟩,[283]⟩,⟨⟨11,32,8⟩,[284]⟩,⟨⟨12,1,8⟩,[]⟩,⟨⟨10,1,12⟩,[]⟩,⟨⟨11,1,12⟩,[]⟩,⟨⟨48,35,12⟩,[207,136]⟩,⟨⟨27,48,12⟩,[255,224]⟩]
private def noPKData4 : Array Row := #[⟨⟨36,48,12⟩,[285,207]⟩,⟨⟨49,48,12⟩,[286,287]⟩,⟨⟨49,44,12⟩,[286,287]⟩,⟨⟨24,1,12⟩,[]⟩,⟨⟨42,59,12⟩,[288,272]⟩,⟨⟨31,40,9⟩,[289,290,291]⟩,⟨⟨32,18,9⟩,[292,293]⟩,⟨⟨33,44,9⟩,[294,295]⟩,⟨⟨33,1,9⟩,[]⟩,⟨⟨34,33,8⟩,[247,101,296]⟩,⟨⟨19,50,12⟩,[297,298,299]⟩,⟨⟨20,1,12⟩,[]⟩,⟨⟨27,39,12⟩,[255,55]⟩,⟨⟨17,48,8⟩,[300,224]⟩,⟨⟨18,44,8⟩,[301,302]⟩,⟨⟨18,44,12⟩,[303,304]⟩,⟨⟨17,1,12⟩,[]⟩,⟨⟨31,33,12⟩,[305,306,307]⟩,⟨⟨17,60,12⟩,[308,309]⟩,⟨⟨36,61,12⟩,[310,137]⟩,⟨⟨23,54,12⟩,[157,157]⟩,⟨⟨16,1,12⟩,[]⟩,⟨⟨43,40,12⟩,[111,311,254]⟩,⟨⟨44,18,12⟩,[163,164]⟩,⟨⟨46,1,12⟩,[]⟩,⟨⟨43,33,12⟩,[209,242,312]⟩,⟨⟨34,50,12⟩,[168,169,313]⟩,⟨⟨15,40,8⟩,[179,180,314]⟩,⟨⟨16,18,8⟩,[182,130]⟩,⟨⟨18,48,12⟩,[303,304]⟩,⟨⟨50,48,12⟩,[315,316]⟩,⟨⟨51,44,12⟩,[317,318]⟩,⟨⟨18,62,12⟩,[319,320]⟩,⟨⟨37,31,9⟩,[321]⟩,⟨⟨38,13,9⟩,[322]⟩,⟨⟨39,35,9⟩,[323,324]⟩,⟨⟨37,24,9⟩,[325]⟩,⟨⟨38,1,9⟩,[]⟩,⟨⟨40,48,9⟩,[326,323]⟩,⟨⟨41,44,9⟩,[327,224]⟩,⟨⟨42,29,8⟩,[136,137]⟩,⟨⟨13,31,12⟩,[328]⟩,⟨⟨14,13,12⟩,[329]⟩,⟨⟨30,54,12⟩,[224,224]⟩,⟨⟨26,48,8⟩,[208,157]⟩,⟨⟨28,48,8⟩,[330,271]⟩,⟨⟨29,44,8⟩,[256]⟩,⟨⟨28,48,12⟩,[330,271]⟩,⟨⟨29,44,12⟩,[256]⟩,⟨⟨37,42,12⟩,[331]⟩,⟨⟨38,28,12⟩,[332]⟩,⟨⟨39,29,12⟩,[333,334]⟩,⟨⟨26,57,12⟩,[335,158]⟩,⟨⟨27,58,12⟩,[336,55]⟩,⟨⟨18,63,12⟩,[303,337]⟩,⟨⟨11,13,12⟩,[147]⟩,⟨⟨48,29,12⟩,[272,338]⟩,⟨⟨42,54,12⟩,[271,207]⟩,⟨⟨23,35,8⟩,[157,158]⟩,⟨⟨52,48,12⟩,[255,224]⟩,⟨⟨53,44,12⟩,[256]⟩,⟨⟨54,48,12⟩,[257,258]⟩,⟨⟨28,44,12⟩,[330,271]⟩,⟨⟨28,64,12⟩,[339,271]⟩]
private def noPKData5 : Array Row := #[⟨⟨29,65,12⟩,[340]⟩,⟨⟨43,40,9⟩,[111,311,341]⟩,⟨⟨44,18,9⟩,[163,164]⟩,⟨⟨45,44,9⟩,[256]⟩,⟨⟨46,1,9⟩,[]⟩,⟨⟨43,33,9⟩,[209,242,342]⟩,⟨⟨46,48,9⟩,[255,224]⟩,⟨⟨47,48,9⟩,[257,258]⟩,⟨⟨19,40,12⟩,[297,298,343]⟩,⟨⟨20,18,12⟩,[163,164]⟩,⟨⟨17,48,12⟩,[171,224]⟩,⟨⟨43,50,12⟩,[111,311,344]⟩,⟨⟨44,1,12⟩,[]⟩,⟨⟨45,1,12⟩,[]⟩,⟨⟨46,39,12⟩,[255,55]⟩,⟨⟨33,60,12⟩,[345,346]⟩,⟨⟨27,61,12⟩,[347,268]⟩,⟨⟨29,1,12⟩,[]⟩,⟨⟨18,39,12⟩,[303,337]⟩,⟨⟨17,62,12⟩,[348,349]⟩,⟨⟨36,66,12⟩,[350,351]⟩,⟨⟨48,35,9⟩,[207,136]⟩,⟨⟨48,29,9⟩,[272,338]⟩,⟨⟨30,35,12⟩,[224,55]⟩,⟨⟨48,54,12⟩,[207,271]⟩,⟨⟨40,57,12⟩,[352,333]⟩,⟨⟨41,58,12⟩,[353,55]⟩,⟨⟨27,63,12⟩,[255,55]⟩,⟨⟨26,64,12⟩,[354,157]⟩,⟨⟨27,65,12⟩,[355,224]⟩,⟨⟨18,67,12⟩,[356,304]⟩,⟨⟨17,67,12⟩,[357,224]⟩,⟨⟨46,60,12⟩,[358,309]⟩,⟨⟨47,61,12⟩,[359,360]⟩,⟨⟨33,62,12⟩,[361,362]⟩,⟨⟨27,66,12⟩,[363,363]⟩,⟨⟨28,1,12⟩,[]⟩,⟨⟨26,1,12⟩,[]⟩,⟨⟨27,57,12⟩,[364,55]⟩,⟨⟨49,63,12⟩,[286,365]⟩,⟨⟨49,39,12⟩,[286,365]⟩,⟨⟨40,64,12⟩,[366,222]⟩,⟨⟨41,65,12⟩,[367,224]⟩,⟨⟨27,67,12⟩,[55,224]⟩,⟨⟨27,60,12⟩,[358,309]⟩,⟨⟨51,1,12⟩,[]⟩,⟨⟨46,62,12⟩,[368,349]⟩,⟨⟨47,66,12⟩,[369,369]⟩,⟨⟨27,64,12⟩,[370,224]⟩,⟨⟨49,67,12⟩,[371,287]⟩,⟨⟨27,62,12⟩,[368,349]⟩,⟨⟨50,1,12⟩,[]⟩]

def noPKRows : Rows := ⟨372,#[noPKData0,noPKData1,noPKData2,noPKData3,noPKData4,noPKData5]⟩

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
    (List.range' 360 12).all (prunedRow safe target model noPKRows)=true := by decide

private theorem noPKJoin0_2 : (List.range' 0 48).all (prunedRow safe target model noPKRows)=true := @mergeChecks (prunedRow safe target model noPKRows) 0 24 24 noPKSlice0 noPKSlice1

private theorem noPKJoin2_4 : (List.range' 48 48).all (prunedRow safe target model noPKRows)=true := @mergeChecks (prunedRow safe target model noPKRows) 48 24 24 noPKSlice2 noPKSlice3

private theorem noPKJoin0_4 : (List.range' 0 96).all (prunedRow safe target model noPKRows)=true := @mergeChecks (prunedRow safe target model noPKRows) 0 48 48 noPKJoin0_2 noPKJoin2_4

private theorem noPKJoin4_6 : (List.range' 96 48).all (prunedRow safe target model noPKRows)=true := @mergeChecks (prunedRow safe target model noPKRows) 96 24 24 noPKSlice4 noPKSlice5

private theorem noPKJoin6_8 : (List.range' 144 48).all (prunedRow safe target model noPKRows)=true := @mergeChecks (prunedRow safe target model noPKRows) 144 24 24 noPKSlice6 noPKSlice7

private theorem noPKJoin4_8 : (List.range' 96 96).all (prunedRow safe target model noPKRows)=true := @mergeChecks (prunedRow safe target model noPKRows) 96 48 48 noPKJoin4_6 noPKJoin6_8

private theorem noPKJoin0_8 : (List.range' 0 192).all (prunedRow safe target model noPKRows)=true := @mergeChecks (prunedRow safe target model noPKRows) 0 96 96 noPKJoin0_4 noPKJoin4_8

private theorem noPKJoin8_10 : (List.range' 192 48).all (prunedRow safe target model noPKRows)=true := @mergeChecks (prunedRow safe target model noPKRows) 192 24 24 noPKSlice8 noPKSlice9

private theorem noPKJoin10_12 : (List.range' 240 48).all (prunedRow safe target model noPKRows)=true := @mergeChecks (prunedRow safe target model noPKRows) 240 24 24 noPKSlice10 noPKSlice11

private theorem noPKJoin8_12 : (List.range' 192 96).all (prunedRow safe target model noPKRows)=true := @mergeChecks (prunedRow safe target model noPKRows) 192 48 48 noPKJoin8_10 noPKJoin10_12

private theorem noPKJoin12_14 : (List.range' 288 48).all (prunedRow safe target model noPKRows)=true := @mergeChecks (prunedRow safe target model noPKRows) 288 24 24 noPKSlice12 noPKSlice13

private theorem noPKJoin14_16 : (List.range' 336 36).all (prunedRow safe target model noPKRows)=true := @mergeChecks (prunedRow safe target model noPKRows) 336 24 12 noPKSlice14 noPKSlice15

private theorem noPKJoin12_16 : (List.range' 288 84).all (prunedRow safe target model noPKRows)=true := @mergeChecks (prunedRow safe target model noPKRows) 288 48 36 noPKJoin12_14 noPKJoin14_16

private theorem noPKJoin8_16 : (List.range' 192 180).all (prunedRow safe target model noPKRows)=true := @mergeChecks (prunedRow safe target model noPKRows) 192 96 84 noPKJoin8_12 noPKJoin12_16

private theorem noPKJoin0_16 : (List.range' 0 372).all (prunedRow safe target model noPKRows)=true := @mergeChecks (prunedRow safe target model noPKRows) 0 192 180 noPKJoin0_8 noPKJoin8_16

private theorem noPKChecked : (List.range noPKRows.size).all (prunedRow safe target model noPKRows)=true := by
  rw [List.range_eq_range']
  exact noPKJoin0_16

def roots : List Nat := [0,1,2]
private theorem rootsChecked : zipped noPKRows model.entries roots (start target)=true := by decide
private theorem sink (b : Nat) (H : b∈[0,1,2]) : safe.next 1 b=1 := by
  simp at H
  rcases H with rfl|rfl|rfl <;> rfl
theorem noWordPK {s t : Nat} {pre ins outs after : List Nat}
    (entry : (s,pre)∈model.entries) (path : Follows model s ins outs t)
    (exit : model.exits.getD t none=some after)
    (alpha : ∀ b∈ins,b∈[0,1,2]) (root : safe.accept (safe.read 0 ins)=true) :
    target.accept (target.read 0 (pre++outs++after))=false :=
  prunedModelExclusion (by unfold prunedCheck; rw [rootsChecked,noPKChecked]; rfl) sink rfl
    entry path exit alpha root
#print axioms noWordPK
end BB6.F368.NoPacketRightCertificate
