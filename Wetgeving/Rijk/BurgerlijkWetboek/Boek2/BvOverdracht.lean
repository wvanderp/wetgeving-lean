import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.BvAandelen

/-!
# Burgerlijk Wetboek Boek 2, titel 5 afdeling 2: aandelen aanbieden, vruchtgebruik, pand en uitkoop (art. 2:195, 2:197, 2:198 en 2:201a)

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Eerst aanbieden aan de anderen (art. 2:195) -/

/-- Een mede-aandeelhouder aan wie wordt aangeboden. -/
@[artikel "2:195" 1]
structure Medeaandeelhouder where
  /-- Het aantal aandelen dat hij op dat moment houdt. -/
  aantal : Nat
  /-- De soort of aanduiding van zijn aandelen, als nummer. -/
  soort : Nat := 0
  /-- Die aandelen zijn volgens de statuten stemrechtloos of winstrechtloos. -/
  zonderStemOfWinst : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:195 lid 1: hoe de aangeboden aandelen over de mede-aandeelhouders worden verdeeld: naar het aantal aandelen dat ieder heeft. Wie aandelen zonder stem of winst heeft, krijgt alleen aandelen van zijn eigen soort aangeboden, tenzij de statuten anders bepalen. -/
@[artikel "2:195" 1]
def art2_195_aanbod (aangeboden soort : Nat) (mede : List Medeaandeelhouder) (statutenRuimer : Bool) : List Nat :=
  evenredig aangeboden (mede.map fun m => if m.zonderStemOfWinst && m.soort != soort && !statutenRuimer then 0 else m.aantal)

/-- **Wie de helft heeft, krijgt de helft aangeboden.** Een investeerder met stemloze aandelen kan zo niet ineens stemrecht kopen, tenzij de statuten het toelaten. -/
theorem art2_195_investeerder : art2_195_aanbod 60 0 [{ aantal := 50 }, { aantal := 100 }] false = [20, 40] ∧ art2_195_aanbod 60 0 [{ aantal := 50 }, { aantal := 100, soort := 1, zonderStemOfWinst := true }] false = [60, 0] ∧
    art2_195_aanbod 60 0 [{ aantal := 50 }, { aantal := 100, soort := 1, zonderStemOfWinst := true }] true = [20, 40] ∧ art2_195_aanbod 60 1 [{ aantal := 50 }, { aantal := 100, soort := 1, zonderStemOfWinst := true }] false = [20, 40] ∧
    art2_195_aanbod 60 0 [{ aantal := 50 }, { aantal := 100, soort := 1 }] false = [20, 40] := by decide

/-- Er worden nooit meer aandelen aangeboden dan er zijn. -/
theorem art2_195_nietMeer (n s : Nat) (m : List Medeaandeelhouder) (r : Bool) : (art2_195_aanbod n s m r).sum ≤ n := evenredig_nietMeer _ _

/-- Wat er voor de overdracht van aandelen in een bv geldt. -/
@[artikel "2:195" 1, artikel "2:195" 3, artikel "2:195" 4]
inductive OverdrachtsregelBv where
  /-- Lid 1: de statuten zeggen niets: eerst aanbieden. -/
  | wettelijk
  /-- De statuten stellen lid 1 opzij en stellen niets anders. -/
  | vrij
  /-- Lid 3: de statuten verbieden overdracht tot en met deze dag. `allenStemdenIn`: alle houders van de betrokken aandelen. -/
  | uitgesloten (tot : Dag) (allenStemdenIn : Bool)
  /-- Lid 4: een andere beperking. `geeftPrijs`: wie dat wil, krijgt de prijs van `Prijsregeling`; `uiterstBezwaarlijk`: zij maakt overdracht onmogelijk of uiterst bezwaarlijk; `doorPrijsregel`: dat komt door een prijsregel waaraan hij is gebonden. -/
  | beperkt (geeftPrijs uiterstBezwaarlijk doorPrijsregel : Bool)
  deriving DecidableEq, Repr

/-- Art. 2:195 lid 1 en 3–5: de regel werkt op deze dag. -/
@[artikel "2:195" 1, artikel "2:195" 3, artikel "2:195" 4, artikel "2:195" 5]
def OverdrachtsregelBv.werkt (r : OverdrachtsregelBv) (op : Dag) : Bool := match r with
  | .wettelijk => true
  | .vrij => false
  | .uitgesloten tot allen => allen && decide (op ≤ tot)
  | .beperkt p b d => p && (!b || d)

/-- Waarom een overdracht aan de regel voorbij kan gaan. -/
@[artikel "2:195" 6, artikel "2:195" 7]
structure Overdrachtsuitzondering where
  /-- Lid 6: hij moet het aandeel volgens de wet aan een eerdere houder teruggeven. -/
  wettelijkeTeruggave : Bool := false
  /-- Lid 7: de rechter verklaarde de regel buiten toepassing. -/
  rechterZetOpzij : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:195: de overdracht is geldig. `gevolgd`: de aandelen zijn aangeboden of de statutaire beperking is nageleefd; bij een verbod kan dat niet. -/
@[artikel "2:195" 1, artikel "2:195" 3, artikel "2:195" 4, artikel "2:195" 5, artikel "2:195" 6, artikel "2:195" 7]
def OverdrachtsregelBv.overdrachtGeldig (r : OverdrachtsregelBv) (op : Dag) (gevolgd : Bool) (u : Overdrachtsuitzondering) : Bool :=
  !r.werkt op || u.wettelijkeTeruggave || u.rechterZetOpzij || (gevolgd && match r with | .uitgesloten .. => false | _ => true)

/-- Art. 2:195 lid 1, laatste zin: hij mag op deze dag vrij overdragen, omdat vaststaat dat niet alles tegen contante betaling wordt gekocht: drie maanden, zoals het minimum bij een nv (art. 2:87 lid 3). -/
@[artikel "2:195" 1]
def art2_195_vrijNaAanbod (nietAllesVerkochtOp : Option Dag) (op : Dag) : Bool := ({ nietAllesVerkocht := nietAllesVerkochtOp } : Aandelenaanbod).vrij op

/-- **Zeggen de statuten van een bv niets, dan moet je je aandelen eerst aan de anderen aanbieden. Zeggen die van een nv niets, dan ben je vrij.** Verkoop je toch meteen aan een vreemde, dan is er niets overgedragen. -/
theorem art2_195_eerstAanbieden : let d := Datum.nr ⟨2026, 9, 1⟩
    OverdrachtsregelBv.wettelijk.overdrachtGeldig d false {} = false ∧ OverdrachtsregelBv.wettelijk.overdrachtGeldig d true {} = true ∧ OverdrachtsregelBv.vrij.overdrachtGeldig d false {} = true ∧ Blokkeringsregeling.overdrachtGeldig {} false false = true ∧
    OverdrachtsregelBv.wettelijk.overdrachtGeldig d false { wettelijkeTeruggave := true } = true ∧ OverdrachtsregelBv.wettelijk.overdrachtGeldig d false { rechterZetOpzij := true } = true ∧
    art2_195_vrijNaAanbod (some d) (Datum.nr ⟨2026, 12, 1⟩) = true ∧ art2_195_vrijNaAanbod (some d) (Datum.nr ⟨2026, 12, 2⟩) = false ∧ art2_195_vrijNaAanbod none d = false := by decide +kernel

/-- **Een bv kan verkopen een paar jaar helemaal verbieden, een nv niet**: bij een nv is een regel die verkoop onmogelijk maakt ongeldig (art. 2:87). Alle betrokken houders moeten het verbod wel hebben gewild. -/
theorem art2_195_lockUp : let tot := Datum.nr ⟨2029, 1, 1⟩; let r := OverdrachtsregelBv.uitgesloten tot true
    r.overdrachtGeldig tot true {} = false ∧ r.overdrachtGeldig (tot + 1) false {} = true ∧ (OverdrachtsregelBv.uitgesloten tot false).overdrachtGeldig tot false {} = true ∧ Blokkeringsregeling.overdrachtGeldig { uiterstBezwaarlijk := true } true false = true ∧
    (OverdrachtsregelBv.beperkt true false false).overdrachtGeldig tot false {} = false ∧ (OverdrachtsregelBv.beperkt true false false).overdrachtGeldig tot true {} = true ∧ (OverdrachtsregelBv.beperkt false false false).overdrachtGeldig tot false {} = true ∧
    (OverdrachtsregelBv.beperkt true true false).overdrachtGeldig tot false {} = true ∧ (OverdrachtsregelBv.beperkt true true true).overdrachtGeldig tot false {} = false := by decide +kernel

/-- Art. 2:195 lid 2: bij een legaat geldt de erflater als degene die overdraagt: alle andere houders krijgen aangeboden, ook een erfgenaam die zelf al aandelen had. `houders`: met hun nummer. -/
@[artikel "2:195" 2]
def art2_195_lid2_aanbod (aangeboden soort erflater : Nat) (houders : List (Nat × Medeaandeelhouder)) (statutenRuimer : Bool) : List Nat :=
  art2_195_aanbod aangeboden soort ((houders.filter (·.1 != erflater)).map (·.2)) statutenRuimer

/-- **Een legaat gaat niet om de andere aandeelhouders heen.** Laat moeder haar aandelen na aan een vriend, dan mogen de anderen eerst; haar dochter, die al aandelen had, doet mee. -/
theorem art2_195_lid2_moeder : art2_195_lid2_aanbod 30 0 7 [(7, { aantal := 30 }), (8, { aantal := 10 }), (9, { aantal := 20 })] false = [10, 20] := by decide

/-- Waarom aandelen zonder de wil van de houder moeten overgaan (art. 2:195 lid 7), en wie dan om opheffing van de regel vraagt. -/
@[artikel "2:195" 7]
inductive Overdrachtsnood where
  | executoriaalBeslag | faillissement | schuldsanering | legaat | toedeling | pandrecht
  deriving DecidableEq, Repr

/-- De verzoeker van art. 2:195 lid 7. -/
@[artikel "2:195" 7]
inductive Overdrachtsverzoeker where
  | executant | curator | bewindvoerder | belanghebbende | pandhouder
  /-- De aandeelhouder zelf, bijvoorbeeld. -/
  | ander
  deriving DecidableEq, Repr

/-- Art. 2:195 lid 7: "onderscheidenlijk": wie in dit geval het verzoek kan doen. -/
@[artikel "2:195" 7]
def Overdrachtsnood.verzoeker : Overdrachtsnood → Overdrachtsverzoeker
  | .executoriaalBeslag => .executant
  | .faillissement => .curator
  | .schuldsanering => .bewindvoerder
  | .legaat | .toedeling => .belanghebbende
  | .pandrecht => .pandhouder

/-- Art. 2:195 lid 7: de rechter kan de regel opzij zetten: de belangen van de verzoeker vorderen dat bepaaldelijk en andere belangen worden niet onevenredig geschaad. Uitkomst: (opzij zetten, inzage in het register gelasten). -/
@[artikel "2:195" 7]
def art2_195_lid7 (n : Overdrachtsnood) (v : Overdrachtsverzoeker) (belangVordert anderenOnevenredigGeschaad : Bool) : Bool × Bool := (v == n.verzoeker && belangVordert && !anderenOnevenredigGeschaad, v == n.verzoeker && (v == .executant || v == .curator))

vereist WetboekVanBurgerlijkeRechtsvordering art "474g" lid 4 voor art2_195_lid7 omdat "art. 2:195 lid 7: de rechter kan van dat lid afwijken"

/-- **De curator kan van de rechter de aandelen vrij mogen verkopen, de aandeelhouder zelf niet.** De maat is streng: het belang moet het echt vorderen. Curator en beslaglegger mogen dan ook het register inzien. -/
theorem art2_195_curator (n : Overdrachtsnood) : art2_195_lid7 .faillissement .curator true false = (true, true) ∧ art2_195_lid7 .executoriaalBeslag .executant true false = (true, true) ∧ art2_195_lid7 .pandrecht .pandhouder true false = (true, false) ∧ (art2_195_lid7 n .ander true false) = (false, false) ∧
    (art2_195_lid7 .faillissement .executant true false) = (false, false) ∧ (art2_195_lid7 .schuldsanering .bewindvoerder true true).1 = false ∧ (art2_195_lid7 .legaat .belanghebbende false false).1 = false ∧ (art2_195_lid7 .toedeling .belanghebbende true false).1 = true ∧
    (art2_195_lid7 .schuldsanering .bewindvoerder true false).1 = true ∧ (art2_195_lid7 .legaat .belanghebbende true false).1 = true := by cases n <;> decide

/-! ## Vruchtgebruik en pand (art. 2:197 en 2:198) -/

-- Art. 2:197 lid 1 en 2:198 lid 1: vruchtgebruik kan niet worden verboden, pand wel, zoals bij aandelen op naam in een nv (art. 2:88 lid 1 en 2:89 lid 1).
attribute [artikel "2:197" 1, artikel "2:198" 1] beperktRechtOpAandeel
-- Art. 2:197 lid 2 en 3: dezelfde verdeling van het stemrecht als in art. 2:88 lid 2 en 3, ook bij het vruchtgebruik van art. 4:19 en 4:21.
attribute [artikel "2:197" 2, artikel "2:197" 3] art2_88_stemtVruchtgebruiker

/-- Een afspraak over het stemrecht die pas na de vestiging van vruchtgebruik of pand is gemaakt (art. 2:197 lid 3 en 2:198 lid 3). -/
@[artikel "2:197" 3, artikel "2:198" 3]
structure LatereStemafspraak where
  schriftelijk : Bool := true
  /-- Erkend door de bv, aan haar betekend, of door haar ingeschreven (art. 2:196a en 2:196b). -/
  erkend : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:197 lid 3 en 2:198 lid 3, laatste zin: (de afspraak geldt tussen partijen, de nieuwe stemgerechtigde kan er bij de bv op stemmen). -/
@[artikel "2:197" 3, artikel "2:198" 3]
def LatereStemafspraak.werking (l : LatereStemafspraak) : Bool × Bool := (l.schriftelijk, l.schriftelijk && l.erkend)

/-- Art. 2:198 lid 2 en 3: de pandhouder stemt. De statuten kunnen hier van beide eerste zinnen afwijken, dus ook als de aandelen vrij aan hem kunnen worden overgedragen; bij vruchtgebruik alleen van de tweede. `voorwaardeVervuld`: een opschortende voorwaarde, zoals
een betalingsachterstand, is vervuld of er is er geen. -/
@[artikel "2:198" 2, artikel "2:198" 3]
def art2_198_pandhouderStemt (s : Stemrechtafspraak) (voorwaardeVervuld : Bool) : Bool :=
  voorwaardeVervuld && s.statutenAnders.getD (s.bepaald && (s.vrijOverdraagbaar || (s.goedgekeurd && s.overgegaan.getD true)))

/-- Art. 2:197 lid 4 en 2:198 lid 4: hij heeft de rechten van een certificaathouder met vergaderrecht. De aandeelhouder zonder stem en de vruchtgebruiker of pandhouder met stem altijd; de laatste zonder stem alleen als de statuten het geven en bij de vestiging
niets anders is bepaald. -/
@[artikel "2:197" 4, artikel "2:198" 4]
def vergaderrechtBijBeperktRecht (houderVanBeperktRecht heeftStem statutenGeven andersBepaald : Bool) : Bool := if houderVanBeperktRecht then heeftStem || (statutenGeven && !andersBepaald) else !heeftStem

/-- Art. 2:197 lid 5: het recht op nieuwe aandelen hoort bij de aandeelhouder, die de vruchtgebruiker de waarde vergoedt voor zover diens recht dat omvat. Uitkomst: dat bedrag. Anders dan bij de nv (art. 2:88 lid 5) hangt het niet van de statuten af. -/
@[artikel "2:197" 5]
def art2_197_lid5_vergoeding (waardeClaim deelVruchtgebruiker : Nat) : Nat := (art2_88_lid5_claim false waardeClaim deelVruchtgebruiker).2

/-- **Een pandhouder zonder stem mag bij een nv meestal in de zaal zitten, bij een bv alleen als de statuten dat zeggen.** De regel is omgedraaid: bij de nv is hij er tenzij het is uitgesloten. -/
theorem art2_198_zaal (o : Bool) : certificaatrechten true false false = true ∧ vergaderrechtBijBeperktRecht true false false false = false ∧ vergaderrechtBijBeperktRecht true false true false = true ∧ vergaderrechtBijBeperktRecht true false true true = false ∧
    vergaderrechtBijBeperktRecht true true false o = true ∧ vergaderrechtBijBeperktRecht false false false o = true ∧ vergaderrechtBijBeperktRecht false true true o = false := by cases o <;> decide

/-- **De bank kan afspreken dat zij pas stemt als de lening misgaat**, en ook na het vestigen van het pand kan dat nog op papier. De bv hoeft er pas rekening mee te houden als zij het weet. -/
theorem art2_198_bank : let s : Stemrechtafspraak := { bepaald := true, vrijOverdraagbaar := true }
    art2_198_pandhouderStemt s false = false ∧ art2_198_pandhouderStemt s true = true ∧ art2_198_pandhouderStemt {} true = false ∧ art2_198_pandhouderStemt { bepaald := true } true = false ∧ art2_198_pandhouderStemt { bepaald := true, goedgekeurd := true } true = true ∧
    art2_198_pandhouderStemt { bepaald := true, goedgekeurd := true, overgegaan := some false } true = false ∧ art2_198_pandhouderStemt { goedgekeurd := true, vrijOverdraagbaar := true } true = false ∧
    LatereStemafspraak.werking {} = (true, false) ∧ LatereStemafspraak.werking { erkend := true } = (true, true) ∧ LatereStemafspraak.werking { schriftelijk := false, erkend := true } = (false, false) := by decide

/-- **De statuten van een bv kunnen een pandhouder het stemrecht altijd onthouden, een vruchtgebruiker die een gewone koper had kunnen zijn niet.** Dat komt door een klein verschil: "de voorgaande twee zinnen" in art. 2:198, "de vorige zin" in art. 2:197. -/
theorem art2_198_tweeZinnen : let s : Stemrechtafspraak := { bepaald := true, vrijOverdraagbaar := true, statutenAnders := some false }
    art2_198_pandhouderStemt s true = false ∧ art2_88_stemtVruchtgebruiker s false false = true ∧ art2_88_stemtVruchtgebruiker {} true false = true ∧ art2_88_stemtVruchtgebruiker {} true true = false ∧
    beperktRechtOpAandeel true false true = true ∧ beperktRechtOpAandeel false false true = false ∧ art2_197_lid5_vergoeding 100 30 = 30 ∧ art2_197_lid5_vergoeding 100 200 = 100 := by decide

/-- **Bij pand op aandelen in een bv is een beding niet altijd genoeg.** Art. 3:247, waar een beding volstaat, geldt "Buiten de gevallen, geregeld in de artikelen 89 en 198 van Boek 2". Volgens art. 2:198: kunnen de aandelen niet vrij aan de bank worden overgedragen, dan moet ook de vergadering (of het orgaan uit de statuten) het goedvinden. Bij het vruchtgebruik van art. 4:19 en 4:21 zeggen
art. 3:219 en 2:197 hetzelfde. -/
theorem art2_198_en_3_247 (e : Bool) : art3_247_stemrechtPandhouder true = true ∧ art2_198_pandhouderStemt { bepaald := true } true = false ∧ art2_198_pandhouderStemt { bepaald := true, vrijOverdraagbaar := true } true = art3_247_stemrechtPandhouder true ∧
    art2_88_stemtVruchtgebruiker {} e false = (Vruchtgebruikhandeling.stemmen e).bevoegd := by cases e <;> decide

/-- Art. 2:198 lid 5: is bij de vestiging bepaald dat de bv het pand niet zelf mag erkennen, dan kan de pandhouder het pas laten erkennen of betekenen wanneer art. 3:239 lid 3 dat bij een vordering toelaat. Zonder dat beding kan hij het altijd. -/
@[artikel "2:198" 5]
def art2_198_lid5_magOpenbaarMaken (stilBedongen tekortgeschoten goedeVrees : Bool) (afgesproken : Option Bool) : Bool := !stilBedongen || pandOpenbaarMaken tekortgeschoten goedeVrees true afgesproken

/-- Art. 2:198 lid 6: verkoopt de pandhouder, dan gelden de regels over overdracht ook voor hem; hij oefent daarin de rechten van de aandeelhouder uit en vervult diens plichten. -/
@[artikel "2:198" 6]
def art2_198_executieGeldig (r : OverdrachtsregelBv) (op : Dag) (pandhouderVolgdeRegel : Bool) (u : Overdrachtsuitzondering) : Bool := r.overdrachtGeldig op pandhouderVolgdeRegel u

/-- **Bij een bv kan een bank aandelen in stilte in pand nemen, bij een gewone nv niet** (art. 2:86c lid 4 geldt alleen voor beursaandelen). Verkopen moet zij langs de andere aandeelhouders, tenzij de rechter anders beslist. -/
theorem art2_198_stil (t v : Bool) (d : Dag) : art2_198_lid5_magOpenbaarMaken true false false none = false ∧ art2_198_lid5_magOpenbaarMaken true true false none = true ∧ art2_198_lid5_magOpenbaarMaken true false true none = true ∧ art2_198_lid5_magOpenbaarMaken false false false none = true ∧ art2_198_lid5_magOpenbaarMaken true false false (some true) = true ∧
    art2_86c_lid4_magOpenbaarMaken {} t v (some true) = false ∧ art2_198_executieGeldig .wettelijk d false {} = false ∧ art2_198_executieGeldig .wettelijk d true {} = true ∧
    art2_198_executieGeldig .wettelijk d false { rechterZetOpzij := (art2_195_lid7 .pandrecht .pandhouder true false).1 } = true := by cases t <;> cases v <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Uitkoop van de kleine minderheid (art. 2:201a) -/

/-- Een vordering tot uitkoop in een bv. -/
@[artikel "2:201a" 1]
structure UitkoopBv where
  /-- Het kapitaal, de verweerders en de bezwaren van lid 4, als bij de nv. -/
  basis : Uitkoop
  /-- De stemmen die de eisers samen in de algemene vergadering kunnen uitbrengen, en alle stemmen. -/
  stemmenEisers : Nat
  stemmenTotaal : Nat
  deriving DecidableEq, Repr

/-- Art. 2:201a lid 1: de eisers hebben samen ten minste 95 procent van het kapitaal en van de stemmen. -/
@[artikel "2:201a" 1]
def UitkoopBv.genoeg (u : UitkoopBv) : Bool := u.basis.genoeg && decide (95 * u.stemmenTotaal ≤ 100 * u.stemmenEisers)

/-- Art. 2:201a lid 1 en 4: de rechter kan de vordering toewijzen. -/
@[artikel "2:201a" 1, artikel "2:201a" 4]
def UitkoopBv.toewijsbaar (u : UitkoopBv) : Bool := u.genoeg && u.basis.toewijsbaar

/-- Art. 2:201a lid 1, 3 en 4: de rechter mag toewijzen. Bij verstek moet hij ambtshalve onderzoeken of de eisers de 95 procent van kapitaal en stemmen halen; de afwijzingsgronden van lid 4 blijven gelden. -/
@[artikel "2:201a" 3, artikel "2:201a" 4]
def UitkoopBv.magToewijzen (u : UitkoopBv) (verstek ambtshalveOnderzocht : Bool) : Bool :=
  u.toewijsbaar && art2_92a_lid3_ambtshalve verstek ambtshalveOnderzocht

-- Art. 2:201a lid 2 en 5–8 luiden als art. 2:92a lid 2 en 5–8.
attribute [artikel "2:201a" 2] art2_92a_rechter
attribute [artikel "2:201a" 5] art2_92a_prijs art2_92a_deskundigen
attribute [artikel "2:201a" 6] art2_92a_lid6_veroordeling art2_92a_lid6_kosten
attribute [artikel "2:201a" 7] art2_92a_lid7_kennisgeving
attribute [artikel "2:201a" 8] art2_92a_lid8_bevrijd art2_92a_lid8_beslag art2_92a_lid8_consignatie art2_92a_lid8_bekendmaking

/-- **Met 96 procent van het geld maar 94 procent van de stemmen kun je bij een bv niemand uitkopen, bij een nv wel.** Aandelen zonder stem tellen wel mee voor het kapitaal (art. 2:24d lid 2). -/
theorem art2_201a_stemmen : let u : UitkoopBv := { basis := { eisers := [{ kapitaal := 96 }], geplaatst := 100 }, stemmenEisers := 95, stemmenTotaal := 100 }
    u.toewijsbaar = true ∧ ({ u with stemmenEisers := 94 } : UitkoopBv).toewijsbaar = false ∧ ({ u with stemmenEisers := 9499, stemmenTotaal := 10000 } : UitkoopBv).toewijsbaar = false ∧ u.basis.toewijsbaar = true ∧
    ({ u with basis := { u.basis with eisers := [{ kapitaal := 94 }] } } : UitkoopBv).toewijsbaar = false ∧ StemrechtVoorTelling.statutairStemloosBv.teltMee "201a" = true ∧
    ({ u with basis := { u.basis with aanEiser := false } } : UitkoopBv).toewijsbaar = false ∧
    ({ u with basis := { u.basis with eisers := [{ kapitaal := 96, wettelijkStemloos := 30 }] } } : UitkoopBv).toewijsbaar = false ∧
    ({ u with basis := { u.basis with prioriteitsaandeel := true } } : UitkoopBv).toewijsbaar = false := by decide

/-- **Verstek maakt de uitkoop niet makkelijker**: de rechter onderzoekt dan zelf de 95 procent van kapitaal en stemmen, en een aandeel met
bijzondere zeggenschap, ernstige schade of een afstand houdt de uitkoop ook dan tegen (art. 2:201a lid 3 en 4). -/
theorem art2_201a_verstek : let u : UitkoopBv := { basis := { eisers := [{ kapitaal := 96 }], geplaatst := 100 }, stemmenEisers := 95, stemmenTotaal := 100 }
    u.magToewijzen true true = true ∧ u.magToewijzen true false = false ∧ u.magToewijzen false false = true ∧
    ({ u with stemmenEisers := 94 } : UitkoopBv).magToewijzen true true = false ∧
    ({ u with basis := { u.basis with prioriteitsaandeel := true } } : UitkoopBv).magToewijzen true true = false ∧
    ({ u with basis := { u.basis with ernstigeSchade := true } } : UitkoopBv).magToewijzen true true = false ∧
    ({ u with basis := { u.basis with afstandGedaan := true } } : UitkoopBv).magToewijzen true true = false := by decide

/-- Zolang en voor zover de prijs niet is betaald, loopt de wettelijke rente ook bij de bv door. -/
theorem art2_201a_rente : let d := Datum.nr ⟨2025, 1, 1⟩; let o := Datum.nr ⟨2026, 1, 1⟩
    art2_92a_prijs (fun _ => 600) 10000 d o [] [] = 10600 ∧ art2_92a_prijs (fun _ => 600) 10000 d o [] [(d, 5000)] = 5300 := by decide +kernel

end Wetgeving.BurgerlijkWetboek
