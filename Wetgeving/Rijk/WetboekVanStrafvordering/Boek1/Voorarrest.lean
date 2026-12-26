import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Jeugd
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.Aanhouding
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.UitdrukkingenStrafrecht

/-!
# Wetboek van Strafvordering, Boek 1, titel IV, tweede afdeling, § 1–3: voorlopige hechtenis (art. 63–79)

Bron: BWBR0001903, toestand van 1 juli 2026.

De gevallen (art. 67 lid 1) staan in `Boek1/VoorlopigeHechtenis.lean`, de politiefase in `Boek1/Aanhouding.lean`. Termijnen van
bevelen staan in dagen van vierentwintig uur en gaan in op het ogenblik van de tenuitvoerlegging; de Algemene termijnenwet
verlengt ze niet, omdat zij vrijheidsbeneming betreffen (art. 4 van die wet).
-/

namespace Wetgeving.WetboekVanStrafvordering

open Wetgeving.WetboekVanStrafrecht (Artikelnr Opsomming)

/-! ## Art. 67 en 67a: gevallen en gronden -/

/-- Art. 67 lid 1 en 2: het geval. Heeft de verdachte geen vaste woon- of verblijfplaats in Nederland, dan volstaat elk misdrijf
met gevangenisstraf waarvan de rechtbanken kennisnemen. -/
@[artikel "67" 1, artikel "67" 2]
def Feit.gevalVoorlopigeHechtenis (f : Feit) (geenVasteVerblijfplaats : Bool) : Bool :=
  f.voorlopigeHechtenis || (geenVasteVerblijfplaats && f.soort == .misdrijf && f.straf.gevangenisstraf.isSome)

/-- Art. 67 lid 4: de artikelen (samenspanning tot of deelneming aan een organisatie voor terreur) waarbij ook gevangenhouding
zonder ernstige bezwaren kan. -/
@[artikel "67" 4]
def art67_lid4_misdrijven : Opsomming := srs!"114b, 120b, 140a, 176b, 289a, 304b, 415b"

/-- Art. 67 lid 3 en 4: zijn ernstige bezwaren aanwezig of niet nodig? Voor bewaring bij elk terroristisch misdrijf niet nodig,
voor gevangenhouding alleen bij de genoemde artikelen. -/
@[artikel "67" 3, artikel "67" 4]
def Verdenking.bezwarenInOrde (v : Verdenking) (soort : Vrijheidsbeneming) : Bool :=
  v.ernstigeBezwaren || match soort with
    | .bewaring => v.terroristisch
    | .gevangenhouding => art67_lid4_misdrijven.bevat v.bepaling.plaats.artikel
    | _ => false

/-- Bij alle zeven misdrijven van lid 4 is de verdenking al uit zichzelf terroristisch: het oogmerk hoeft niet te worden
aangetoond. -/
theorem art67_lid4_altijdTerroristisch : ["114b", "120b", "140a", "176b", "289a", "304b", "415b"].length = 7 ∧
    ([sr!"114b", sr!"120b", sr!"140a", sr!"176b", sr!"289a", sr!"304b", sr!"415b"].all fun a =>
      art138d_terroristischMisdrijf ⟨a, 1, 0⟩ {}) = true := by decide

/-- Een gewichtige reden van maatschappelijke veiligheid (art. 67a lid 2). -/
@[artikel "67a" 2]
inductive GewichtigeReden where
  /-- 1°: twaalf jaar of meer, en de rechtsorde is ernstig geschokt. -/
  | geschokteRechtsorde
  /-- 2°: gevaar voor een misdrijf waarop zes jaar of meer staat (`jaren`), of dat staat, gezondheid of personen in gevaar brengt,
  of algemeen gevaar voor goederen geeft (`gevaar`). -/
  | herhalingsgevaar (jaren : Nat) (gevaar : Bool)
  /-- 3°: gevaar voor herhaling van een vermogens- of geweldsdelict, binnen vijf jaar na een onherroepelijke veroordeling voor zo'n
  misdrijf (ook elders in de EU, lid 4) tot een vrijheidsbenemende of -beperkende sanctie of taakstraf. -/
  | veelpleger (jarenSindsVeroordeling : Nat) (gevaarHerhaling : Bool)
  /-- 4°: geweld op een openbare plaats of tegen iemand met een publieke taak, onrust, en berechting binnen zeventien dagen en
  achttien uur na de aanhouding (`minutenTotBerechting`). -/
  | snelleBerechting (openbaarOfPubliekeTaak onrust : Bool) (minutenTotBerechting : Nat)
  /-- 5°: redelijkerwijs noodzakelijk om de waarheid anders dan door verklaringen van de verdachte aan het licht te brengen. -/
  | waarheidsvinding (noodzakelijk : Bool)
  deriving DecidableEq, Repr

/-- Art. 67a lid 2 onder 3°: de misdrijven voor de veelplegersgrond. -/
@[artikel "67a" 2]
def art67a_3_misdrijven : Opsomming := srs!"285, 300, 310, 311, 321, 322, 323a, 326, 326a, 326e, 350, 416, 417bis, 420bis, 420quater"

/-- Art. 67a lid 2 onder 4°: de misdrijven voor de grond van snelle berechting. Personen met een publieke taak verlenen het publiek
hulp of diensten in het algemeen belang (lid 5). -/
@[artikel "67a" 2, artikel "67a" 5]
def art67a_4_misdrijven : Opsomming := srs!"141, 157, 285, 300 t/m 303, 350"

/-- De misdrijven van 3° zijn artikel voor artikel genoemd: 420bis is niet 420bis.1. -/
example : art67a_3_misdrijven.bevat sr!"420bis.1" = false ∧ art67a_3_misdrijven.bevat sr!"311" = true := by decide

/-- Art. 67a lid 2 onder 4°: de termijn voor de berechting, in minuten. -/
@[artikel "67a" 2]
def art67a_4_termijn : Nat := etmaal 17 + uur 18

/-- **Zeventien dagen en achttien uur is ophouden, drie dagen verzekering en veertien dagen bewaring.** De snelle berechting moet dus
klaar zijn vóór de gevangenhouding, gerekend zonder verlenging van de inverzekeringstelling. -/
theorem art67a_4_opgebouwd : art67a_4_termijn = art59a_termijn + etmaal 14 := by decide

/-- Art. 67a lid 2: is dit een gewichtige reden bij deze verdenking? -/
@[artikel "67a" 2, artikel "67a" 4]
def GewichtigeReden.aanwezig (v : Verdenking) (rechtsordeGeschokt : Bool) : GewichtigeReden → Bool
  | .geschokteRechtsorde => v.feit.jarenOfMeer 12 && rechtsordeGeschokt
  | .herhalingsgevaar jaren gevaar => decide (6 ≤ jaren) || gevaar
  | .veelpleger sinds gevaar => art67a_3_misdrijven.bevat v.bepaling.plaats.artikel && decide (sinds < 5) && gevaar
  | .snelleBerechting plaats onrust minuten =>
      art67a_4_misdrijven.bevat v.bepaling.plaats.artikel && plaats && onrust && decide (minuten ≤ art67a_4_termijn)
  | .waarheidsvinding nodig => nodig

/-- Alles wat de rechter weegt voor een bevel tot voorlopige hechtenis. -/
structure Hechtenisafweging where
  verdenking : Verdenking
  geenVasteVerblijfplaats : Bool := false
  /-- Art. 67a lid 1 onder a: ernstig gevaar voor vlucht. -/
  vluchtgevaar : Bool := false
  /-- Art. 67a lid 1 onder b, met de rechtsordetoets van lid 2 onder 1°. -/
  redenen : List GewichtigeReden := []
  rechtsordeGeschokt : Bool := false
  /-- Art. 67a lid 3: waarschijnlijk geen onvoorwaardelijke vrijheidsstraf of maatregel, of een kortere dan de hechtenis. -/
  langerDanVerwachteStraf : Bool := false
  deriving DecidableEq, Repr

/-- Art. 67a lid 1 en 2: is er een grond? -/
@[artikel "67a" 1, artikel "67a" 2]
def Hechtenisafweging.grond (h : Hechtenisafweging) : Bool :=
  h.vluchtgevaar || h.redenen.any (·.aanwezig h.verdenking h.rechtsordeGeschokt)

/-- **Mag een bevel van deze soort worden gegeven?** Geval (art. 67 lid 1–2), bezwaren (lid 3–4), grond (art. 67a lid 1–2) en de
verwachte straf (lid 3). -/
@[artikel "67", artikel "67a" 1, artikel "67a" 3]
def Hechtenisafweging.toegestaan (h : Hechtenisafweging) (soort : Vrijheidsbeneming) : Bool :=
  soort.voorlopigeHechtenis && h.verdenking.feit.gevalVoorlopigeHechtenis h.geenVasteVerblijfplaats &&
    h.verdenking.bezwarenInOrde soort && h.grond && !h.langerDanVerwachteStraf

/-- Zonder grond geen hechtenis, hoe zwaar het feit ook is. -/
theorem art67a_grondNodig (h : Hechtenisafweging) (s : Vrijheidsbeneming) (g : h.grond = false) : h.toegestaan s = false := by
  simp [Hechtenisafweging.toegestaan, g]

/-! ## Art. 63–66a: de bevelen en hun duur -/

/-- Art. 63 lid 1–3: kan de rechter-commissaris bewaring bevelen? Op vordering van de officier; de verdachte wordt vooraf gehoord,
tenzij dat niet kan worden afgewacht. Ziet hij meteen geen grond, dan wijst hij af. -/
@[artikel "63" 1, artikel "63" 2, artikel "63" 3, artikel "63" 4]
def art63_bewaring (h : Hechtenisafweging) (vorderingOfficier gehoord nietAfTeWachten : Bool) : Bool :=
  vorderingOfficier && h.toegestaan .bewaring && (gehoord || nietAfTeWachten)

/-- Art. 63 lid 5 en 6: kan de officier al bij de vordering tot bewaring aankondigen dat hij het jeugdstrafrecht wil laten toepassen?
Bij een verdachte die tijdens het misdrijf achttien tot en met tweeëntwintig was (dezelfde groep als art. 77c Sr); de reclassering
adviseert en art. 493 geldt overeenkomstig. -/
@[artikel "63" 5, artikel "63" 6]
def art63_lid5_jongvolwassene (leeftijdBijFeit : Nat) : Bool := decide (18 ≤ leeftijdBijFeit) && decide (leeftijdBijFeit < 23)

/-- Dit is precies de groep waarvoor art. 77c Sr jeugdstrafrecht toelaat. -/
theorem art63_lid5_als77c (l : Nat) :
    art63_lid5_jongvolwassene l =
      (WetboekVanStrafrecht.strafstelsel l true { persoonlijkheid := true } == .jeugd && decide (18 ≤ l)) := by
  rcases Nat.lt_or_ge l 23 with h | h
  · exact (by decide : ∀ l < 23, art63_lid5_jongvolwassene l =
      (WetboekVanStrafrecht.strafstelsel l true { persoonlijkheid := true } == .jeugd && decide (18 ≤ l))) l h
  · have h1 : ¬ l < 12 := by omega
    have h2 : ¬ l < 16 := by omega
    have h3 : ¬ l < 18 := by omega
    have h4 : ¬ l < 23 := by omega
    simp [art63_lid5_jongvolwassene, WetboekVanStrafrecht.strafstelsel, art486_vervolgbaar, h1, h2, h3, h4]

/-- Art. 64 lid 1: de bewaring duurt ten hoogste veertien dagen. -/
@[artikel "64" 1]
def art64_maximum : Nat := 14

/-- Art. 66 lid 1 en 3: gevangenhouding of gevangenneming duurt met hoogstens twee verlengingen samen ten hoogste negentig
dagen. -/
@[artikel "66" 1, artikel "66" 3]
def art66_maximum : Nat := 90

/-- Art. 66 lid 3: bij een terroristisch misdrijf kan daarna nog twee jaar worden verlengd, telkens met hoogstens negentig dagen. Het
wetboek zegt niet hoeveel dagen een jaar heeft; hier 730 (twee keer 365). Met een schrikkeljaar is het een dag meer. -/
@[artikel "66" 3]
def art66_terrorismeExtra : Nat := 730

/-- Een reeks bevelen tot gevangenhouding of gevangenneming vóór de zitting: het eerste bevel en de verlengingen, in dagen. -/
structure Gevangenhouding where
  eerste : Nat
  verlengingen : List Nat := []
  /-- De verdenking betreft een terroristisch misdrijf. -/
  terroristisch : Bool := false
  deriving DecidableEq, Repr

def Gevangenhouding.totaal (g : Gevangenhouding) : Nat := g.eerste + g.verlengingen.sum

/-- Art. 66 lid 1, 3 en 4: is de reeks toegestaan? Bij een gewoon misdrijf hoogstens twee verlengingen en samen negentig dagen. Bij
een terroristisch misdrijf kan er na negentig dagen nog twee jaar bij, in stukken van hoogstens negentig dagen; die behandeling is
openbaar. -/
@[artikel "66" 1, artikel "66" 3, artikel "66" 4]
def Gevangenhouding.toegestaan (g : Gevangenhouding) : Bool :=
  decide (g.eerste ≤ art66_maximum) &&
    ((decide (g.verlengingen.length ≤ 2) && decide (g.totaal ≤ art66_maximum)) ||
      (g.terroristisch && g.verlengingen.all (fun d => decide (d ≤ art66_maximum)) &&
        decide (g.totaal ≤ art66_maximum + art66_terrorismeExtra)))

theorem Gevangenhouding.hoogstens (g : Gevangenhouding) (h : g.toegestaan = true) :
    g.totaal ≤ if g.terroristisch then 820 else 90 := by
  simp only [Gevangenhouding.toegestaan, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  have e1 : art66_maximum = 90 := rfl
  have e2 : art66_terrorismeExtra = 730 := rfl
  rcases h.2 with h | h
  · split <;> omega
  · rw [ite_eq_left h.1.1]; omega

/-- Art. 67 lid 4: gevangenhouding zonder ernstige bezwaren: telkens hoogstens tien dagen, samen hoogstens dertig. -/
@[artikel "67" 4]
def art67_lid4_reeks (duren : List Nat) : Bool := duren.all (fun d => decide (d ≤ 10)) && decide (duren.sum ≤ 30)

/-- Het voorarrest vóór de aanvang van de zitting, in minuten en dagen. -/
structure Voorarrest where
  /-- De ophouding op de klok, van aanhouding tot inverzekeringstelling, in minuten. -/
  ophouding : Nat
  verzekering : Inverzekeringstelling
  bewaring : Nat
  gevangenhouding : Gevangenhouding
  deriving DecidableEq, Repr

/-- Elke schakel blijft binnen haar grens. Voor de ophouding geldt negen uur plus de nachturen. -/
@[artikel "56a" 2, artikel "58" 2, artikel "64" 1, artikel "66"]
def Voorarrest.toegestaan (v : Voorarrest) : Bool :=
  decide (v.ophouding ≤ uur 18) && v.verzekering.rechtmatig && decide (v.bewaring ≤ art64_maximum) && v.gevangenhouding.toegestaan

/-- De duur in minuten. -/
def Voorarrest.duur (v : Voorarrest) : Nat :=
  v.ophouding + v.verzekering.duur + v.verzekering.verlenging + etmaal v.bewaring + etmaal v.gevangenhouding.totaal

/-- **Het langst mogelijke voorarrest vóór de eerste zitting is honderdtien dagen en achttien uur.** Dat is ophouden (18 uur met
nachturen), zes dagen inverzekeringstelling, veertien dagen bewaring en negentig dagen gevangenhouding. Een terroristisch
misdrijf maakt er 840 dagen en achttien uur van. Onderbrekingen (art. 68) en een nieuw bevel (art. 66a) tellen niet mee. -/
theorem Voorarrest.maximum (v : Voorarrest) (h : v.toegestaan = true) :
    v.duur ≤ etmaal (if v.gevangenhouding.terroristisch then 840 else 110) + uur 18 := by
  simp only [Voorarrest.toegestaan, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 : v.ophouding ≤ 1080 := h.1.1.1
  have h2 := v.verzekering.hoogstensZesDagen h.1.1.2
  have h3 : v.bewaring ≤ 14 := h.1.2
  have h4 := v.gevangenhouding.hoogstens h.2
  have e : ∀ n, etmaal n = 1440 * n := fun n => by simp only [etmaal, uur, art136_dagInUren]; omega
  have u : uur 18 = 1080 := rfl
  simp only [Voorarrest.duur, e, u] at *
  split at h4 <;> rename_i t <;> simp only [t, ite_true, Bool.false_eq_true, ite_false] <;> omega

/-- Het maximum wordt gehaald. -/
theorem Voorarrest.maximumBereikbaar : ∃ v : Voorarrest, v.toegestaan = true ∧ v.duur = etmaal 110 + uur 18 :=
  ⟨{ ophouding := uur 18
     verzekering := { feit := ⟨.misdrijf, .andereWet true, {}⟩, bevoegdGegeven := true, vooraf_verhoord := true
                      belangOnderzoek := true, bevelInOrde := true, ingang := 0, duur := etmaal 3, verlenging := etmaal 3
                      dringendNoodzakelijk := true }
     bewaring := 14, gevangenhouding := { eerste := 30, verlengingen := [30, 30] } }, by decide, by decide⟩

/-- **Zonder ernstige bezwaren kan iemand vierenveertig dagen in voorlopige hechtenis zitten**: veertien dagen bewaring en drie keer tien
dagen gevangenhouding, bij verdenking van bijvoorbeeld deelneming aan een terroristische organisatie. -/
theorem art67_lid4_zonderBezwaren (duren : List Nat) (h : art67_lid4_reeks duren = true) : art64_maximum + duren.sum ≤ 44 := by
  simp only [art67_lid4_reeks, Bool.and_eq_true, decide_eq_true_eq] at h
  have : art64_maximum = 14 := rfl
  omega

/-- Art. 65: wie de gevangenhouding of gevangenneming beveelt, en wanneer. -/
@[artikel "65" 1, artikel "65" 2, artikel "65" 3]
inductive Bevelsituatie where
  /-- Lid 1: gevangenhouding van wie in bewaring zit, op vordering; vooraf gehoord of schriftelijk afgezien. -/
  | uitBewaring (vordering inBewaring gehoordOfAfstand : Bool)
  /-- Lid 2: gevangenneming na aanvang van de zitting, ambtshalve of op vordering. -/
  | tijdensZitting (zittingBegonnen : Bool)
  /-- Lid 3: gevangenneming, nodig om uitlevering te verkrijgen. -/
  | uitlevering
  deriving DecidableEq, Repr

@[artikel "65" 1, artikel "65" 2, artikel "65" 3]
def Bevelsituatie.mogelijk : Bevelsituatie → Bool
  | .uitBewaring vordering bewaring gehoord => vordering && bewaring && gehoord
  | .tijdensZitting begonnen => begonnen
  | .uitlevering => true

/-- Art. 64 lid 2 en 3: de rechter-commissaris of de officier laat vrij zodra de gronden zijn vervallen. Tegen een afwijzing van de
bewaring of een vrijlating door de rechter-commissaris staat voor de officier veertien dagen hoger beroep open. -/
@[artikel "64" 2, artikel "64" 3]
def art64_hogerBeroepTot (beschikking : Dag) : Dag := uitersteDag beschikking 14

/-- Art. 66 lid 2 en 75 lid 1: tot welke dag het bevel doorloopt als het op de zitting is gegeven, of het onderzoek binnen de termijn
is begonnen: zestig dagen na de dag van de einduitspraak. -/
@[artikel "66" 2]
def art66_lid2_laatsteDag (einduitspraak : Dag) : Dag := einduitspraak + 60

/-- **Zodra de zitting begint, heeft de hechtenis tot de uitspraak geen maximum meer.** Het wetboek begrenst alleen de schorsing van de
zitting (art. 282); de duur van het proces niet. -/
theorem art66_lid2_geenMaximum (n : Nat) : ∃ uitspraak, n ≤ art66_lid2_laatsteDag uitspraak := ⟨n, by simp [art66_lid2_laatsteDag]⟩

/-- Een vergeten verlenging (art. 66a). -/
@[artikel "66a"]
structure VergetenVerlenging where
  verdenking : Verdenking
  /-- Lid 1: het bevel is verlopen en de verdachte zit nog vast. -/
  verlopenEnNogVast : Bool
  /-- Lid 1 onder a. -/
  verzuimOfficier : Bool
  /-- Lid 1 onder b. -/
  voorwaardenBestaanNog : Bool
  /-- Lid 2 en 3: gehoord, of behoorlijk opgeroepen na betekening in persoon. -/
  gehoordOfOpgeroepen : Bool
  /-- Lid 4: uren tussen de indiening van de vordering en de beslissing. -/
  urenTotBeslissing : Nat
  deriving DecidableEq, Repr

/-- Art. 66a: kan de rechtbank alsnog gevangenneming bevelen? Alleen bij een misdrijf waarop acht jaar of meer staat, binnen
vierentwintig uur. Zonder dagvaarding beslist de raadkamer (lid 5). -/
@[artikel "66a" 1, artikel "66a" 2, artikel "66a" 3, artikel "66a" 4, artikel "66a" 5]
def VergetenVerlenging.alsnogGevangenneming (v : VergetenVerlenging) : Bool :=
  v.verlopenEnNogVast && v.verzuimOfficier && v.voorwaardenBestaanNog && v.verdenking.feit.jarenOfMeer 8 &&
    v.gehoordOfOpgeroepen && decide (v.urenTotBeslissing ≤ 24)

/-- Art. 66a lid 6: de maximumtermijnen van art. 75 lid 3 en 282 gelden ook voor het nieuwe bevel. -/
@[artikel "66a" 6]
def art66a_lid6 : List String := ["75", "282"]

/-- Art. 67b: kan de hechtenis ook, of alleen, voor een ander feit worden bevolen? Bij een vordering tot (verlenging van)
gevangenhouding, voor een feit met voorlopige hechtenis, en niet meer na betekening van de dagvaarding. Het feit komt dan in de
omschrijving van het bevel. -/
@[artikel "67b" 1, artikel "67b" 2, artikel "67b" 3, artikel "67b" 4]
def art67b_anderFeit (anderFeit : Feit) (bijVorderingGevangenhouding dagvaardingBetekend : Bool) : Bool :=
  anderFeit.voorlopigeHechtenis && bijVorderingGevangenhouding && !dagvaardingBetekend

/-! ## Art. 68–74: onderbreking, opheffing en rechtsmiddelen -/

/-- Art. 68 lid 1: het einde van een bevel van `duur` dagen, als de termijn `stilgestaan` dagen niet liep omdat de verdachte zich
onttrok of om een andere reden vastzat. -/
@[artikel "68" 1]
def art68_einde (ingang : Dag) (duur stilgestaan : Nat) : Dag := ingang + duur + stilgestaan

/-- Art. 68 lid 1, tweede zin: zat hij bij het bevel al een straf uit, dan wordt die geschorst; de hechtenis gaat zo veel mogelijk van
die straf af. -/
@[artikel "68" 1]
def art68_restStraf (rest hechtenis : Nat) : Nat := rest - hechtenis

/-- Art. 68 lid 2–4: verlenging door een bezwaarschrift tegen de dagvaarding (art. 262): tot dertig dagen na de onherroepelijke
beslissing. Is de aanvang van de zitting uitgesteld, dan kan de rechtbank hoogstens dertig dagen toevoegen. -/
@[artikel "68" 2, artikel "68" 3, artikel "68" 4]
def art68_bezwaarschrift (einde : Dag) (beslissingOnherroepelijk : Option Dag) (uitstel : Nat) : Dag :=
  match beslissingOnherroepelijk with
  | some d => max einde (d + 30)
  | none => einde + min uitstel 30

/-- Wie opheffing in gang zet (art. 69 lid 1). -/
@[artikel "69" 1]
inductive Opheffingsinitiatief where
  | ambtshalve | verdachte | rechterCommissaris | officier
  deriving DecidableEq, Repr

/-- Art. 69 lid 1–3: kan de rechtbank op dit initiatief opheffen? Van een bewaring niet op voordracht van de rechter-commissaris of
vordering van de officier: die kunnen de verdachte zelf vrijlaten (art. 64 lid 2). Wie voor het eerst opheffing verzoekt, wordt
gehoord (lid 2); de officier kan intussen al vrijlaten (lid 3). -/
@[artikel "69" 1, artikel "69" 2, artikel "69" 3]
def Opheffingsinitiatief.mogelijk (bewaring : Bool) : Opheffingsinitiatief → Bool
  | .ambtshalve | .verdachte => true
  | .rechterCommissaris | .officier => !bewaring

/-- Art. 70: wat een kennisgeving van niet verdere vervolging met het bevel doet: het vervalt. De officier kan het nog drie dagen laten gelden als hij
alleen vindt dat een ander college bevoegd is, en sinds 1 januari 2026 ook als hij de zaak wil verenigen met een strafzaak bij een andere rechtbank. -/
@[artikel "70" 1, artikel "70" 2]
def art70_blijftGelden (alleenOnbevoegd anderCollegeBevoegd wilVerenigen bepaald : Bool) : Nat :=
  if ((alleenOnbevoegd && anderCollegeBevoegd) || wilVerenigen) && bepaald then 3 else 0

/-- **Vereniging met een zaak elders kost de verdachte hoogstens drie dagen extra cel**, en zonder bepaling van de officier geen. -/
theorem art70_vereniging (o a : Bool) : art70_blijftGelden o a true true = 3 ∧ art70_blijftGelden o a true false = 0 := by
  cases o <;> cases a <;> decide

/-- Een rechtsmiddel van de verdachte tegen een bevel van de rechtbank (art. 71). -/
@[artikel "71"]
structure Hechtenisberoep where
  /-- Een verlenging; anders het bevel tot gevangenhouding of gevangenneming zelf. -/
  verlenging : Bool
  /-- Lid 2: hij ging al in beroep tegen de gevangenhouding of een eerdere verlenging. -/
  eerderBeroep : Bool := false
  /-- Lid 2: bij de verlenging is het feit aangevuld of gewijzigd (art. 67b). -/
  feitGewijzigd : Bool := false
  tenuitvoergelegd : Dag
  ingesteld : Dag
  deriving DecidableEq, Repr

/-- Art. 71 lid 1 en 2: is het beroep ontvankelijk? Drie dagen na de tenuitvoerlegging, en één keer. -/
@[artikel "71" 1, artikel "71" 2, artikel "71" 4]
def Hechtenisberoep.ontvankelijk (b : Hechtenisberoep) : Bool :=
  tijdig b.tenuitvoergelegd 3 b.ingesteld && (!b.verlenging || !b.eerderBeroep || b.feitGewijzigd)

/-- **Tegen de gevangenhouding of tegen een verlenging, niet allebei.** -/
theorem art71_eenmaal (b : Hechtenisberoep) (h1 : b.verlenging = true) (h2 : b.eerderBeroep = true) (h3 : b.feitGewijzigd = false) :
    b.ontvankelijk = false := by simp [Hechtenisberoep.ontvankelijk, h1, h2, h3]

/-- Art. 71 lid 3: de officier heeft veertien dagen als de rechtbank anders dan op zijn vordering opheft. -/
@[artikel "71" 3]
def art71_officierTot (beschikking : Dag) (opVorderingOfficier : Bool) : Option Dag :=
  if opVorderingOfficier then none else some (uitersteDag beschikking 14)

/-- De einduitspraak, voor de vraag wat er met het bevel gebeurt (art. 72). -/
@[artikel "72"]
structure Hechtenisuitspraak where
  /-- De onvoorwaardelijk opgelegde vrijheidsstraf in dagen; 0 als er geen is. -/
  straf : Nat
  /-- Een onvoorwaardelijke maatregel die vrijheidsbeneming meebrengt of kan meebrengen. -/
  maatregel : Bool := false
  /-- Lid 5: de voorlopige hechtenis, met de inverzekeringstelling, in dagen. -/
  ondergaan : Nat
  deriving DecidableEq, Repr

/-- Wat er met het bevel gebeurt. -/
inductive Bevelgevolg where
  | meteenOpgeheven
  /-- Opgeheven over zoveel dagen, als de hechtenis even lang is als de straf. -/
  | opgehevenOver (dagen : Nat)
  /-- Loopt door tot zestig dagen na de uitspraak (art. 66 lid 2). -/
  | looptDoor
  deriving DecidableEq, Repr

/-- Art. 72 lid 3–5: het gevolg van de einduitspraak. -/
@[artikel "72" 3, artikel "72" 4, artikel "72" 5]
def Hechtenisuitspraak.gevolg (u : Hechtenisuitspraak) : Bevelgevolg :=
  if u.maatregel then .looptDoor
  else if u.straf ≤ u.ondergaan then .meteenOpgeheven
  else if u.straf - u.ondergaan < 60 then .opgehevenOver (u.straf - u.ondergaan)
  else .looptDoor

/-- **Lid 4 en art. 66 lid 2 sluiten op elkaar aan.** Wie zonder maatregel in hechtenis blijft, heeft na de zestig dagen van art. 66
lid 2 zijn straf nog niet uitgezeten; niemand zit door het bevel langer dan zijn straf. -/
theorem art72_nooitLangerDanStraf (u : Hechtenisuitspraak) (m : u.maatregel = false) (h : u.gevolg = .looptDoor) :
    u.ondergaan + 60 ≤ u.straf := by
  unfold Hechtenisuitspraak.gevolg at h
  rw [m] at h
  simp only [Bool.false_eq_true, ite_false] at h
  split at h
  · cases h
  · split at h
    · cases h
    · omega

/-- Art. 72 lid 1, 2 en 6: hoe lang het bevel na een uitspraak zonder oordeel over de zaak nog geldt, in dagen. -/
@[artikel "72" 1, artikel "72" 2, artikel "72" 6]
inductive Procesuitspraak where
  | buitenVervolging
  /-- Lid 2: de rechter acht een ander college bevoegd en laat het bevel nog zes dagen gelden. -/
  | onbevoegd (anderBevoegdEnBepaald : Bool)
  /-- Lid 6: nietige dagvaarding; `achtJaar`: op het misdrijf staat acht jaar of meer; `bepaald`: door de rechter bepaalde duur. -/
  | nietigeDagvaarding (achtJaar : Bool) (bepaald : Nat)
  deriving DecidableEq, Repr

@[artikel "72" 1, artikel "72" 2, artikel "72" 6]
def Procesuitspraak.nogDagen : Procesuitspraak → Nat
  | .buitenVervolging => 0
  | .onbevoegd bepaald => if bepaald then 6 else 0
  | .nietigeDagvaarding achtJaar n => if achtJaar then min n 30 else 0

/-- Art. 72a: tegen het laten voortduren na een nietige dagvaarding kan de verdachte binnen drie dagen in hoger beroep. -/
@[artikel "72a" 1, artikel "72a" 2]
def art72a_laatsteDag (uitspraak : Dag) : Dag := uitersteDag uitspraak 3

/-- Art. 73: bevelen en opheffingen zijn dadelijk uitvoerbaar, behalve de uitgestelde opheffing van art. 72 lid 4. Het bevel gaat in
bij de aanhouding of, als er al een bevel in dezelfde zaak loopt, bij het einde daarvan. -/
@[artikel "73" 1, artikel "73" 2]
def art73_ingang (aanhouding : Dag) (eindeVorigBevel : Option Dag) : Dag := eindeVorigBevel.getD aanhouding

/-- Art. 74: volgt opheffing uit een beslissing van het hof of de Hoge Raad vóór beroep van de einduitspraak, dan wordt zij daarbij
gelast. -/
@[artikel "74"]
def art74_opheffingGelasten (voorBeroepEinduitspraak volgtUitBeslissing : Bool) : Bool := voorBeroepEinduitspraak && volgtUitBeslissing

/-! ## Art. 75: hechtenis in hoger beroep -/

/-- De verlengingen in hoger beroep (art. 75 lid 3): na de zestig dagen van art. 66 lid 2, in dagen. -/
structure Appelverlenging where
  eerste : Nat
  volgende : List Nat := []
  deriving DecidableEq, Repr

/-- Art. 75 lid 3: het totaal vanaf de einduitspraak in eerste aanleg. -/
@[artikel "75" 3]
def Appelverlenging.totaal (a : Appelverlenging) : Nat := 60 + a.eerste + a.volgende.sum

/-- Art. 75 lid 3: is de reeks toegestaan? Een verlenging duurt hoogstens honderdtwintig dagen en de geldigheidsduur kan daarna nog
twee keer worden verlengd; alles samen hoogstens honderdtachtig dagen na de einduitspraak. -/
@[artikel "75" 3]
def Appelverlenging.toegestaan (a : Appelverlenging) : Bool :=
  decide (a.eerste ≤ 120) && decide (a.volgende.length ≤ 2) && decide (a.totaal ≤ 180)

/-- **Wie meteen de volle honderdtwintig dagen neemt, kan niet meer verlengen.** Met de zestig dagen van art. 66 lid 2 is het maximum
van honderdtachtig dan bereikt. -/
theorem art75_volledigBenut (a : Appelverlenging) (h : a.toegestaan = true) (e : a.eerste = 120) : a.volgende.sum = 0 := by
  simp only [Appelverlenging.toegestaan, Bool.and_eq_true, decide_eq_true_eq] at h
  have h' : 60 + a.eerste + a.volgende.sum ≤ 180 := h.2
  omega

/-- Art. 75 lid 1: na beroep beslist de rechter in hoogste feitelijke aanleg. Een extra grond is dan dat het vonnis een
vrijheidsbeneming oplegde die minstens zo lang duurt als de hechtenis na verlenging. -/
@[artikel "75" 1]
def art75_lid1_extraGrond (opgelegd hechtenisNaVerlenging : Nat) : Bool := decide (hechtenisNaVerlenging ≤ opgelegd)

/-- Art. 75 lid 2: gevangenneming vóór de zitting in hoger beroep alleen bij alsnog gerezen ernstige bezwaren; een veroordeling in
eerste aanleg kan daarvoor volstaan. -/
@[artikel "75" 2]
def art75_lid2_gevangenneming (nieuweErnstigeBezwaren veroordelendVonnis geval66a : Bool) : Bool :=
  geval66a || nieuweErnstigeBezwaren || veroordelendVonnis

/-- Art. 75 lid 4: verlenging vóór de zitting in hoger beroep alleen bij een onvoorwaardelijke straf die minstens zo lang duurt als de
hechtenis na verlenging, een maatregel, of beroep tegen een onbevoegdverklaring waarbij het bevel doorliep. -/
@[artikel "75" 4, artikel "75" 7]
def art75_lid4_verlengen (u : Hechtenisuitspraak) (verlenging : Nat) (onbevoegdMetDoorlopendBevel : Bool) : Bool :=
  decide (u.ondergaan + verlenging ≤ u.straf) || u.maatregel || onbevoegdMetDoorlopendBevel

/-- Art. 75 lid 6: het hof heft het bevel op als de hechtenis even lang is als de tenuitvoerlegging van de straf, tenzij er een maatregel
is. -/
@[artikel "75" 6, artikel "75" 7]
def art75_lid6_opheffen (tenuitvoerleggingStraf ondergaan : Nat) (maatregel : Bool) : Bool :=
  decide (tenuitvoerleggingStraf ≤ ondergaan) && !maatregel

/-- Art. 75 lid 5 en 8: na de uitspraak in hoger beroep loopt het bevel door tot die onherroepelijk is; na terug- of verwijzing door de
Hoge Raad nog dertig dagen. -/
@[artikel "75" 5, artikel "75" 8]
def art75_laatsteDag (onherroepelijk verwezen : Option Dag) : Option Dag :=
  match verwezen with
  | some d => some (d + 30)
  | none => onherroepelijk

/-! ## Art. 77–79: horen en vorm van het bevel -/

/-- Wie de verdachte na opneming hoort (art. 77 lid 2). -/
@[artikel "77" 2]
inductive Verhoorder where
  | rechterCommissaris | lidRechtbank | lidHoogsteFeitelijkeAanleg
  deriving DecidableEq, Repr

/-- Art. 77 lid 1 en 2: moet hij binnen vierentwintig uur worden gehoord, en door wie? Niet als hem bij zijn verhoor al is gezegd dat
het bevel zou komen. -/
@[artikel "77" 1, artikel "77" 2, artikel "77" 3]
def art77_verhoor (aangekondigdBijVerhoor zittingBegonnen beroepAangetekend : Bool) : Option Verhoorder :=
  if aangekondigdBijVerhoor then none
  else some (if beroepAangetekend then .lidHoogsteFeitelijkeAanleg else if zittingBegonnen then .lidRechtbank else .rechterCommissaris)

/-- Een bevel tot voorlopige hechtenis of tot verlenging (art. 78). -/
@[artikel "78"]
structure Hechtenisbevel where
  gedagtekendEnOndertekend : Bool
  /-- Lid 2: feit, ernstige bezwaren en de omstandigheden waaruit de gronden van art. 67a blijken. -/
  feitOmschreven : Bool
  bezwarenOmschreven : Bool
  grondenOmschreven : Bool
  verdachteAangewezen : Bool
  /-- Lid 5: betekend vóór of bij de tenuitvoerlegging. -/
  betekend : Bool
  /-- Lid 6: zo spoedig mogelijk schriftelijk vertaald. -/
  vertaald : Bool := false
  deriving DecidableEq, Repr

/-- Art. 78 en 79: is het bevel in orde? Een bevel tot opheffing of een weigering daarvan wordt onverwijld betekend. -/
@[artikel "78" 1, artikel "78" 2, artikel "78" 3, artikel "78" 4, artikel "78" 5, artikel "78" 6, artikel "79"]
def Hechtenisbevel.inOrde (b : Hechtenisbevel) (tolkNodig : Bool) : Bool :=
  b.gedagtekendEnOndertekend && b.feitOmschreven && b.bezwarenOmschreven && b.grondenOmschreven && b.verdachteAangewezen &&
    b.betekend && (!tolkNodig || b.vertaald)

/-- **Een bevel tot bewaring zonder ernstige bezwaren past niet bij art. 78.** Art. 67 lid 4 laat het toe bij een terroristisch misdrijf,
maar art. 78 lid 2 eist nog altijd de feiten waarop de ernstige bezwaren zijn gegrond. -/
theorem art78_zonderBezwaren (b : Hechtenisbevel) (t : Bool) (h : b.bezwarenOmschreven = false) : b.inOrde t = false := by
  simp [Hechtenisbevel.inOrde, h]

end Wetgeving.WetboekVanStrafvordering
