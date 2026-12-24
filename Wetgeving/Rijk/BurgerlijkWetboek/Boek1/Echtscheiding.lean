import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.GeregistreerdPartnerschap
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Gemeenschap

/-!
# Burgerlijk Wetboek Boek 1, titel 9 en 10: echtscheiding en scheiding van tafel en bed (art. 1:149–1:183)

Bron: BWBR0002656, toestand 1 januari 2024 (`BWBR0002656_2024-01-01_0.xml`), geldend op de
peildatum 9 februari 2024. <https://wetten.overheid.nl/BWBR0002656/2024-02-09>

De duur van partneralimentatie (art. 1:157) is die van na 1 januari 2020. De AOW-leeftijd komt als datum binnen: art. 7a van de Algemene Ouderdomswet staat nog niet in Lean.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Einde van het huwelijk en verzoek (art. 1:149–1:154) -/

/-- Art. 1:149: hoe een huwelijk eindigt. -/
@[artikel "1:149"]
inductive Huwelijkseinde where
  | dood
  | nieuweRelatieNaVermissing
  | echtscheiding
  | ontbindingNaTafelEnBed
  deriving DecidableEq, Repr

/-- Een verzoek tot scheiding. -/
@[artikel "1:150", artikel "1:151", artikel "1:154" 1]
structure Scheidingsverzoek where
  gezamenlijk : Bool
  /-- Bij een eenzijdig verzoek: stelt de rechter duurzame ontwrichting vast? Bij een gezamenlijk verzoek volstaat het oordeel van beide echtgenoten. -/
  duurzaamOntwricht : Bool
  alTafelEnBedGescheiden : Bool := false
  /-- Art. 1:154 lid 2: bij een gezamenlijk verzoek kan ieder zich terugtrekken tot de uitspraak. -/
  ingetrokken : Bool := false
  /-- Art. 1:153 lid 1: de ander verliest uitzicht op een (nabestaanden)pensioen en verweert zich daarmee. -/
  pensioenverweer : Bool := false
  voorzieningGetroffen : Bool := false
  /-- Art. 1:153 lid 2: de ander kan zelf voorzieningen treffen, of de ontwrichting is vooral aan hem te wijten. -/
  uitzonderingPensioenverweer : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1:150, 1:151, 1:153 en 1:154: wordt de echtscheiding uitgesproken? -/
@[artikel "1:150", artikel "1:151", artikel "1:153" 1, artikel "1:153" 2, artikel "1:154" 1, artikel "1:154" 2]
def Scheidingsverzoek.toewijzen (v : Scheidingsverzoek) : Bool :=
  !v.alTafelEnBedGescheiden && !v.ingetrokken &&
    if v.gezamenlijk then true else v.duurzaamOntwricht && (!v.pensioenverweer || v.voorzieningGetroffen || v.uitzonderingPensioenverweer)

/-- **Schuld houdt een scheiding niet tegen**: zij telt alleen bij het pensioenverweer, en daar in het voordeel van wie wil scheiden. -/
theorem art1_153_schuld (v : Scheidingsverzoek) (h : v.toewijzen = true) : { v with uitzonderingPensioenverweer := true }.toewijzen = true := by
  revert h
  obtain ⟨a, b, c, d, e, f, g⟩ := v
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> decide

/-- Art. 1:155: pensioen dat tussen huwelijk en scheiding is opgebouwd wordt verevend, tenzij beiden dat volgens de Wet verevening pensioenrechten bij scheiding hebben uitgesloten. Hoeveel, zegt die wet. -/
@[artikel "1:155"]
def art1_155_verevening (opgebouwdTijdensHuwelijk uitgeslotenVolgensWet : Bool) : Bool := opgebouwdTijdensHuwelijk && !uitgeslotenVolgensWet

vereist WetVereveningPensioenrechtenBijScheiding voor art1_155_verevening omdat "art. 1:155: het recht op verevening en de uitsluiting"

/-! ## Partneralimentatie (art. 1:156–1:160) -/

/-- Art. 1:156 lid 1 en 2: recht op een uitkering heeft wie niet genoeg heeft voor zijn levensonderhoud en dat in redelijkheid ook niet kan verdienen. De rechter "kan": hoeveel volgt uit art. 1:397. Hij kan ook rekening houden met het overlijden van
de betaler. -/
@[artikel "1:156" 1, artikel "1:156" 2]
def art1_156_behoeftig (onvoldoendeInkomsten kanVerwerven : Bool) : Bool := onvoldoendeInkomsten && !kanVerwerven

/-- De gegevens voor de duur van de alimentatie. -/
@[artikel "1:157" 1, artikel "1:157" 2, artikel "1:157" 3, artikel "1:157" 4]
structure Alimentatieduur where
  huwelijk : Datum
  /-- Indiening van het verzoek: daarop wordt de duur van vijftien jaar gemeten (lid 2 en 3). -/
  verzoek : Datum
  /-- Lid 6: inschrijving van de echtscheiding; daar begint de termijn. -/
  inschrijving : Datum
  geborenGerechtigde : Datum
  /-- De dag waarop de gerechtigde de AOW-leeftijd bereikt (art. 7a Algemene Ouderdomswet). -/
  aowDatum : Datum
  /-- Lid 4: geboortedatum van het jongste kind uit het huwelijk. -/
  jongsteKind : Option Datum := none
  deriving DecidableEq, Repr

/-- De duur van het huwelijk in hele maanden, tot een dag. -/
def maandenTussen (van tot : Datum) : Nat := 12 * (tot.jaar - van.jaar) + tot.maand - van.maand - (if tot.dag < van.dag then 1 else 0)

/-- "langer [...] dan vijftien jaren": meer dan precies vijftien jaar op de dag van het verzoek. -/
def Alimentatieduur.langHuwelijk (a : Alimentatieduur) : Bool := decide ((a.huwelijk.plusJaren 15).nr < a.verzoek.nr)

/-- Lid 1: de helft van de duur van het huwelijk, hoogstens vijf jaar. Het model telt de duur in hele maanden tot de inschrijving, want dan eindigt het huwelijk (art. 1:163); de tekst noemt voor lid 1 geen einddatum. -/
@[artikel "1:157" 1, artikel "1:157" 6]
def Alimentatieduur.lid1 (a : Alimentatieduur) : Dag := (a.inschrijving.plusMaanden (min 60 (maandenTussen a.huwelijk a.inschrijving / 2))).nr

/-- Lid 2: lang getrouwd en hoogstens tien jaar van de AOW-leeftijd: tot die leeftijd. De afstand wordt gemeten op de dag van het verzoek. -/
@[artikel "1:157" 2]
def Alimentatieduur.lid2 (a : Alimentatieduur) : Option Dag :=
  if a.langHuwelijk && decide (a.aowDatum.nr ≤ (a.verzoek.plusJaren 10).nr) then some a.aowDatum.nr else none

/-- Lid 3: lang getrouwd, geboren op of vóór 1 januari 1970 en meer dan tien jaar van de AOW-leeftijd: tien jaar. -/
@[artikel "1:157" 3]
def Alimentatieduur.lid3 (a : Alimentatieduur) : Option Dag :=
  if a.langHuwelijk && decide (a.geborenGerechtigde.nr ≤ Datum.nr ⟨1970, 1, 1⟩) && decide ((a.verzoek.plusJaren 10).nr < a.aowDatum.nr) then
    some (a.inschrijving.plusJaren 10).nr else none

/-- Lid 4: tot het jongste kind uit het huwelijk twaalf is. -/
@[artikel "1:157" 4]
def Alimentatieduur.lid4 (a : Alimentatieduur) : Option Dag := a.jongsteKind.map fun k => (k.plusJaren 12).nr

/-- **Art. 1:157: de dag waarop de alimentatie van rechtswege eindigt**, als de rechter geen termijn heeft bepaald: de langste van de vier (lid 5). -/
@[artikel "1:157" 1, artikel "1:157" 5, artikel "1:157" 6]
def Alimentatieduur.einde (a : Alimentatieduur) : Dag := max a.lid1 (max (a.lid2.getD 0) (max (a.lid3.getD 0) (a.lid4.getD 0)))

/-- Wie langer dan de wettelijke termijn betaalt, doet dat niet op grond van de wet: de uitzonderingen kunnen alleen verlengen. -/
theorem art1_157_nooitKorter (a : Alimentatieduur) : a.lid1 ≤ a.einde := Nat.le_max_left ..

/-- **Eén dag huwelijk kan vijf jaar alimentatie schelen.** Geboren in 1965, op de dag af vijftien jaar getrouwd: vijf jaar. Eén dag later het verzoek indienen: tien jaar. -/
theorem art1_157_eenDag :
    let a : Alimentatieduur := ⟨⟨2005, 3, 1⟩, ⟨2020, 3, 1⟩, ⟨2020, 9, 1⟩, ⟨1965, 6, 1⟩, ⟨2032, 9, 1⟩, none⟩
    Kalender.datumVan a.einde = ⟨2025, 9, 1⟩ ∧ Kalender.datumVan { a with verzoek := ⟨2020, 3, 2⟩ }.einde = ⟨2030, 9, 1⟩ := by decide +kernel

/-- **Een pasgeboren kind telt zwaarder dan een kort huwelijk**: na één jaar huwelijk met een baby duurt de alimentatie twaalf jaar in plaats van een halfjaar. -/
theorem art1_157_babykind :
    let a : Alimentatieduur := ⟨⟨2023, 1, 1⟩, ⟨2023, 10, 1⟩, ⟨2024, 1, 1⟩, ⟨1995, 1, 1⟩, ⟨2063, 1, 1⟩, none⟩
    Kalender.datumVan a.einde = ⟨2024, 7, 1⟩ ∧ Kalender.datumVan { a with jongsteKind := some ⟨2024, 1, 1⟩ }.einde = ⟨2036, 1, 1⟩ := by decide +kernel

vereist AlgemeneOuderdomswet art "7a" voor Alimentatieduur.lid2 omdat "art. 1:157 lid 2: de AOW-leeftijd"
vereist AlgemeneOuderdomswet art "7a" voor Alimentatieduur.lid3 omdat "art. 1:157 lid 3: de AOW-leeftijd"

/-- Art. 1:156 lid 3: een termijn van de rechter kan korter zijn dan de wettelijke, niet langer. -/
@[artikel "1:156" 3]
def art1_156_lid3_einde (a : Alimentatieduur) (rechter : Option Dag) : Dag := match rechter with | some d => min d a.einde | none => a.einde

/-- Art. 1:157 lid 7: verlenging als het einde naar redelijkheid en billijkheid niet kan worden gevergd; vragen kan tot drie maanden na het einde. -/
@[artikel "1:157" 7]
def art1_157_lid7_verlengen (einde verzoek : Dag) (nietTeVergen : Bool) : Bool := nietTeVergen && decide (verzoek < Kalender.maandenLater einde 3)

/-- Art. 1:158 en 1:159: een overeenkomst over alimentatie. -/
@[artikel "1:158", artikel "1:159" 1, artikel "1:159" 2, artikel "1:159" 3]
structure Alimentatieovereenkomst where
  /-- Zonder termijn geldt art. 1:157 lid 1–5 en 7. -/
  termijn : Option Dag := none
  /-- Art. 1:159 lid 1: schriftelijk bedongen dat de rechter haar niet wijzigt bij andere omstandigheden. -/
  nietWijzigingsbeding : Bool := false
  gesloten : Dag
  verzoekScheiding : Dag
  deriving DecidableEq, Repr

@[artikel "1:158"]
def Alimentatieovereenkomst.einde (o : Alimentatieovereenkomst) (a : Alimentatieduur) : Dag := o.termijn.getD a.einde

/-- Art. 1:159 lid 2: het beding houdt stand als het verzoek al liep of binnen drie maanden volgde. -/
@[artikel "1:159" 1, artikel "1:159" 2]
def Alimentatieovereenkomst.bedingGeldt (o : Alimentatieovereenkomst) : Bool :=
  o.nietWijzigingsbeding && decide (o.verzoekScheiding ≤ Kalender.maandenLater o.gesloten 3)

/-- Art. 1:159 lid 1 en 3 (en 1:401 zonder beding): wijzigen kan bij een geldig beding alleen als de wijziging zo ingrijpend is dat iemand er niet aan mag worden gehouden. -/
@[artikel "1:159" 1, artikel "1:159" 3]
def Alimentatieovereenkomst.wijzigen (o : Alimentatieovereenkomst) (gewijzigdeOmstandigheden zoIngrijpend : Bool) : Bool :=
  if o.bedingGeldt then zoIngrijpend else gewijzigdeOmstandigheden

/-- Art. 1:159a: tegen de gemeente die bijstand verhaalt helpt zo'n overeenkomst niet. -/
@[artikel "1:159a"]
def art1_159a_werktTegenGemeente (_o : Alimentatieovereenkomst) : Bool := false

vereist Participatiewet voor art1_159a_werktTegenGemeente omdat "art. 1:159a: verhaal van bijstand (paragraaf 6.5)"

/-- Wat de alimentatiegerechtigde daarna doet. -/
@[artikel "1:160"]
inductive NieuweRelatie where
  | geen
  | trouwt
  | geregistreerdPartnerschap
  /-- Samenleven met een ander "als waren zij gehuwd". -/
  | samenlevenAlsGehuwd
  /-- Een relatie zonder gezamenlijke huishouding en wederzijdse verzorging. -/
  | andereRelatie
  deriving DecidableEq, Repr

/-- Art. 1:160: de plicht eindigt; ook als de nieuwe relatie later stopt, want de tekst laat haar niet herleven. -/
@[artikel "1:160"]
def NieuweRelatie.eindigtAlimentatie : NieuweRelatie → Bool
  | .trouwt | .geregistreerdPartnerschap | .samenlevenAlsGehuwd => true
  | _ => false

/-! ## Totstandkoming en huis (art. 1:163–1:165) -/

/-- Een beschikking die moet worden ingeschreven. -/
@[artikel "1:163" 1, artikel "1:163" 2, artikel "1:163" 3, artikel "1:173" 1, artikel "1:173" 2, artikel "1:173" 3, artikel "1:80e" 2]
structure Scheidingsbeschikking where
  krachtVanGewijsde : Dag
  verzoekInschrijving : Option Dag
  ingeschreven : Option Dag
  deriving DecidableEq, Repr

/-- Art. 1:163, 1:173 en 1:80e lid 2: de scheiding komt pas tot stand door inschrijving: bij echtscheiding en ontbinding in de registers van de burgerlijke stand, bij scheiding van tafel en bed in het huwelijksgoederenregister. Wie dat niet binnen zes
maanden vraagt, blijft getrouwd. -/
@[artikel "1:163" 1, artikel "1:163" 3, artikel "1:173" 1, artikel "1:173" 3, artikel "1:80e" 2]
def Scheidingsbeschikking.totStand (b : Scheidingsbeschikking) : Option Dag :=
  if b.verzoekInschrijving.any (fun d => decide (d ≤ Kalender.maandenLater b.krachtVanGewijsde 6)) then b.ingeschreven else none

/-- **Zonder tijdige inschrijving geen scheiding, wat de rechter ook besliste.** De gemeenschap is dan geacht te zijn doorgelopen (art. 1:99 lid 3). -/
theorem art1_163_vergeten (g : Dag) (i : Option Dag) : (⟨g, none, i⟩ : Scheidingsbeschikking).totStand = none ∧ art1_99_lid3_doorgelopen true false = true := ⟨rfl, rfl⟩

/-- Art. 1:165 en 1:175: wie bij de inschrijving in de (ook) van de ander zijnde woning woont, kan daar met toestemming van de rechter zes maanden blijven, tegen een redelijke vergoeding. Zolang werkt een handeling van de ander zonder zijn toestemming niet
tegen hem, tenzij de rechtbank dat opheft (lid 3). -/
@[artikel "1:165" 1, artikel "1:165" 2, artikel "1:165" 3, artikel "1:175" 1, artikel "1:175" 2, artikel "1:175" 3]
def art1_165_magBlijven (toegekend bewoondeBijInschrijving : Bool) (ingeschreven op : Dag) : Bool :=
  toegekend && bewoondeBijInschrijving && decide (ingeschreven ≤ op) && decide (op < Kalender.maandenLater ingeschreven 6)

/-! ## Scheiding van tafel en bed (art. 1:169–1:183) -/

/-- Art. 1:169 lid 1 en 2: dezelfde grond en hetzelfde verzoek als een echtscheiding. Art. 1:153 (pensioenverweer) en 1:160 staan niet in de lijst. -/
@[artikel "1:169" 1, artikel "1:169" 2]
def art1_169_vanToepassing : List String := ["1:151", "1:154", "1:155", "1:156", "1:157", "1:158", "1:159", "1:159a"]

/-- **Wie van tafel en bed gescheiden is en gaat samenwonen, verliest zijn alimentatie niet**: art. 1:160 geldt niet, en volgens art. 1:169 lid 3 eindigt de plicht bij ontbinding van het huwelijk. Pas dan geldt art. 1:160 (art. 1:182). -/
@[artikel "1:169" 3]
theorem art1_169_samenwonen : art1_169_vanToepassing.contains "1:160" = false ∧ art1_169_vanToepassing.contains "1:153" = false ∧
    NieuweRelatie.samenlevenAlsGehuwd.eindigtAlimentatie = true := by decide

/-- Art. 1:176 lid 1: verzoening werkt vanaf de inschrijving op verzoek van beiden, niet vanaf het weer samenleven. Daarna geldt `regelsTijdensRelatie` (lid 2). -/
@[artikel "1:176" 1]
def art1_176_verzoend (eensluidendVerzoek ingeschreven : Bool) : Bool := eensluidendVerzoek && ingeschreven

/-- Een verzoek om het huwelijk na scheiding van tafel en bed te ontbinden. -/
@[artikel "1:179" 1, artikel "1:179" 2, artikel "1:180" 1, artikel "1:180" 2, artikel "1:181"]
structure Ontbindingsverzoek where
  gezamenlijk : Bool
  gescheidenSinds : Dag
  verzoek : Dag
  /-- Art. 1:179 lid 2 en 1:180 lid 2 onder b: aanhoudend wangedrag van de ander. -/
  wangedrag : Bool := false
  /-- Art. 1:179 lid 2: de termijn die de rechter dan bepaalt, in maanden, ten minste twaalf. -/
  bekortTot : Nat := 36
  pensioenverweer : Bool := false
  voorzieningGetroffen : Bool := false
  anderKanZelfVoorzien : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1:179–1:181: samen kan het altijd; alleen na drie jaar, of na minstens een jaar bij wangedrag, en met hetzelfde pensioenverweer als bij echtscheiding. -/
@[artikel "1:179" 1, artikel "1:179" 2, artikel "1:180" 1, artikel "1:180" 2, artikel "1:181"]
def Ontbindingsverzoek.toewijzen (o : Ontbindingsverzoek) : Bool :=
  o.gezamenlijk ||
    (decide (Kalender.maandenLater o.gescheidenSinds (if o.wangedrag then max 12 (min 36 o.bekortTot) else 36) ≤ o.verzoek) &&
      (!o.pensioenverweer || o.voorzieningGetroffen || o.anderKanZelfVoorzien || o.wangedrag))

/-- **Echtscheiding kan meteen, ontbinding na scheiding van tafel en bed pas na drie jaar**, als de ander niet meewerkt. Wie eenmaal van tafel en bed gescheiden is, kan niet terug naar de snelle weg (art. 1:150). -/
theorem art1_179_langereWeg :
    ({ gezamenlijk := false, duurzaamOntwricht := true } : Scheidingsverzoek).toewijzen = true ∧
      ({ gezamenlijk := false, duurzaamOntwricht := true, alTafelEnBedGescheiden := true } : Scheidingsverzoek).toewijzen = false ∧
      ({ gezamenlijk := false, gescheidenSinds := Datum.nr ⟨2021, 2, 10⟩, verzoek := Datum.nr ⟨2024, 2, 9⟩ } : Ontbindingsverzoek).toewijzen = false := by decide +kernel

/-- Art. 1:182: de alimentatie na de ontbinding is de termijn van art. 1:157, verminderd met de tijd dat er tijdens de scheiding van tafel en bed al een plicht was. In dagen; de duur van het huwelijk telt tot de inschrijving van die scheiding. -/
@[artikel "1:182"]
def art1_182_resterend (termijn alVerplicht : Nat) : Nat := termijn - alVerplicht

/-- De omweg over tafel en bed levert dus nooit méér alimentatie op dan de termijn van art. 1:157 zelf. -/
theorem art1_182_geenVoordeel (t v : Nat) (h : v ≤ t) : v + art1_182_resterend t v = t := by simp [art1_182_resterend]; omega

/-- Art. 1:183: ook de ontbinding komt pas tot stand door inschrijving. Art. 1:163 lid 2 en 3 (verzoek, zes maanden) en 1:166 gelden mee, dus
dezelfde regel als bij de echtscheiding. -/
@[artikel "1:183" 1, artikel "1:183" 2]
def art1_183_ontbonden (s : Scheidingsbeschikking) : Option Dag := s.totStand

end Wetgeving.BurgerlijkWetboek
