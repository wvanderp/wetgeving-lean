import Wetgeving.Rijk.Grondwet.H01.Grondslag

/-!
# Grondwet, art. 19–23: werk, bestaanszekerheid, leefmilieu, gezondheid en onderwijs

Bron: BWBR0001840, toestand 22 februari 2023 (`BWBR0001840_2023-02-22_0.xml`), geldend op de peildatum
9 februari 2024. <https://wetten.overheid.nl/BWBR0001840/2024-02-09>

De meeste bepalingen leggen de overheid een taak op zonder te zeggen hoeveel zij moet doen. Een burger kan daar in het
algemeen geen aanspraak op baseren; de tekst zegt dat niet zelf. `Zorgplicht` legt vast wie de taak heeft en waarover.
Art. 20 lid 3 en art. 23 lid 2, 4 en 7 gaan verder en geven wel een uitkomst per geval.
-/

namespace Wetgeving.Grondwet

/-! ## Zorgplichten -/

/-- Wie een taak krijgt. -/
inductive Adressaat where
  /-- "de overheid": Rijk en decentrale lichamen. -/
  | overheid
  /-- "de regering" (art. 42 lid 1): Koning en ministers. -/
  | regering
  deriving DecidableEq, Repr

/-- De onderwerpen van zorg in hoofdstuk 1. -/
@[artikel "19" 1, artikel "20" 1, artikel "21", artikel "22", artikel "23" 1]
inductive Zorgonderwerp where
  | werkgelegenheid | bestaanszekerheid | spreidingWelvaart
  | bewoonbaarheid | leefmilieu
  | volksgezondheid | woongelegenheid | ontplooiing | vrijetijdsbesteding
  | onderwijs
  deriving DecidableEq, Repr

/-- Art. 19 lid 1, 20 lid 1, 21, 22 en 23 lid 1: het artikel, het lid en wie de zorg heeft. -/
@[artikel "19" 1, artikel "20" 1, artikel "21", artikel "22" 1, artikel "22" 2, artikel "22" 3, artikel "23" 1]
def zorgplicht : Zorgonderwerp → Nat × Option Nat × Adressaat
  | .werkgelegenheid => (19, some 1, .overheid)
  | .bestaanszekerheid | .spreidingWelvaart => (20, some 1, .overheid)
  | .bewoonbaarheid | .leefmilieu => (21, none, .overheid)
  | .volksgezondheid => (22, some 1, .overheid)
  | .woongelegenheid => (22, some 2, .overheid)
  | .ontplooiing | .vrijetijdsbesteding => (22, some 3, .overheid)
  | .onderwijs => (23, some 1, .regering)

/-- Alleen onderwijs is "een voorwerp van de aanhoudende zorg der regering"; elke andere zorg rust op de hele overheid. -/
theorem zorgplicht_regering (o : Zorgonderwerp) : (zorgplicht o).2.2 = .regering ↔ o = .onderwijs := by
  cases o <;> decide

/-! ## Art. 19: arbeid -/

/-- Art. 19 lid 2: rechtspositie, bescherming bij het werk en medezeggenschap. -/
@[artikel "19" 2]
def art19_lid2_arbeid : Opdracht := ⟨.regelen, true⟩

vereist BurgerlijkWetboek art "7:610" voor art19_lid2_arbeid omdat "rechtspositie: de arbeidsovereenkomst"
vereist Arbeidsomstandighedenwet voor art19_lid2_arbeid omdat "bescherming bij de arbeid"

/-- Art. 19 lid 3: "Het recht van iedere Nederlander op vrije keuze van arbeid wordt erkend, behoudens de beperkingen bij
of krachtens de wet gesteld." Voor niet-Nederlanders geldt deze waarborg niet. -/
@[artikel "19" 3]
def art19_lid3_beperkingToegestaan (nederlander : Bool) (g : Grondslag) : Bool := !nederlander || bijOfKrachtensDeWet g

vereist WetArbeidVreemdelingen voor art19_lid3_beperkingToegestaan omdat "werkverbod zonder vergunning, alleen voor vreemdelingen"

/-! ## Art. 20: sociale zekerheid en bijstand -/

/-- Art. 20 lid 2: regels over aanspraken op sociale zekerheid. -/
@[artikel "20" 2]
def art20_lid2_socialeZekerheid : Opdracht := ⟨.regelen, true⟩

/-- Art. 20 lid 3: "Nederlanders hier te lande, die niet in het bestaan kunnen voorzien, hebben een bij de wet te regelen
recht op bijstand van overheidswege." -/
@[artikel "20" 3]
def art20_lid3_recht (nederlander hierTeLande kanInBestaanVoorzien : Bool) : Bool :=
  nederlander && hierTeLande && !kanInBestaanVoorzien

/-- Art. 20 lid 3: de wetgever moet het recht regelen. -/
@[artikel "20" 3]
def art20_lid3_regeling : Opdracht := ⟨.regelen, true⟩

vereist Participatiewet art "11" voor art20_lid3_recht omdat "wie recht heeft op bijstand"

/-- Niet iedereen op wie de bestaanszekerheid van lid 1 ziet ("de bevolking"), heeft het recht van lid 3: een
niet-Nederlander zonder middelen ontleent er niets aan. -/
theorem art20_lid3_alleenNederlanders (h b : Bool) : art20_lid3_recht false h b = false := rfl

/-! ## Art. 23: onderwijs -/

/-- Eisen waarmee de overheid de vrijheid van onderwijs kan beperken. -/
@[artikel "23" 2]
inductive Onderwijseis where
  | toezicht | onderzoekBekwaamheid | onderzoekZedelijkheid
  | anders
  deriving DecidableEq, Repr

/-- Art. 23 lid 2: "Het geven van onderwijs is vrij, behoudens het toezicht van de overheid en, voor wat bij de wet
aangewezen vormen van onderwijs betreft, het onderzoek naar de bekwaamheid en de zedelijkheid van hen die onderwijs
geven, een en ander bij de wet te regelen." -/
@[artikel "23" 2]
def art23_lid2_beperkingToegestaan (e : Onderwijseis) (vormAangewezenBij g : Grondslag) : Bool :=
  Wetsterm.regelen.toegestaan g &&
    match e with
    | .toezicht => true
    | .onderzoekBekwaamheid | .onderzoekZedelijkheid => bijDeWet vormAangewezenBij
    | .anders => false

vereist WetOpHetPrimairOnderwijs art "3" voor art23_lid2_beperkingToegestaan omdat "bekwaamheid en verklaring omtrent het gedrag"

/-- Een vergunning om onderwijs te mogen geven past er niet in: zij is geen toezicht en geen onderzoek. -/
theorem art23_lid2_geenVergunning (v g : Grondslag) : art23_lid2_beperkingToegestaan .anders v g = false := by
  simp [art23_lid2_beperkingToegestaan]

/-- Art. 23 lid 3: het openbaar onderwijs wordt "bij de wet geregeld", met eerbiediging van ieders godsdienst of
levensovertuiging (open norm). -/
@[artikel "23" 3]
def art23_lid3_regelingToegestaan (g : Grondslag) (eerbiedigtOvertuiging : Bool) : Bool :=
  Wetsterm.regelen.toegestaan g && eerbiedigtOvertuiging

vereist WetOpHetPrimairOnderwijs art "46" voor art23_lid3_regelingToegestaan omdat "karakter van het openbaar onderwijs"

/-- Hoe een gemeente of een Caribisch openbaar lichaam voor openbaar lager onderwijs zorgt. -/
@[artikel "23" 4]
structure OpenbaarOnderwijsaanbod where
  /-- Voldoend openbaar algemeen vormend lager onderwijs in een genoegzaam aantal openbare scholen. -/
  voldoende : Bool
  /-- Een afwijking volgens bij de wet te stellen regels. -/
  afwijkingToegelaten : Bool := false
  /-- Er is gelegenheid zulk onderwijs te ontvangen, al dan niet in een openbare school. -/
  gelegenheid : Bool := false
  deriving DecidableEq, Repr

/-- Art. 23 lid 4. Een afwijking mag alleen "mits tot het ontvangen van zodanig onderwijs gelegenheid wordt gegeven". -/
@[artikel "23" 4]
def art23_lid4_voldaan (a : OpenbaarOnderwijsaanbod) : Bool := a.voldoende || (a.afwijkingToegelaten && a.gelegenheid)

/-- Een gemeente zonder openbare school voldoet als de afwijking is toegelaten en kinderen elders terechtkunnen. -/
example : art23_lid4_voldaan { voldoende := false, afwijkingToegelaten := true, gelegenheid := true } = true := rfl

/-- Een eis van deugdelijkheid aan onderwijs dat de overheid betaalt. -/
@[artikel "23" 5, artikel "23" 6]
structure Deugdelijkheidseis where
  grondslag : Grondslag
  bijzonderOnderwijs : Bool
  algemeenVormendLager : Bool
  /-- Lid 5: de vrijheid van richting is in acht genomen. -/
  eerbiedigtRichting : Bool
  /-- Lid 6: de vrije keuze van leermiddelen en aanstelling van onderwijzers is geëerbiedigd. -/
  eerbiedigtLeermiddelenEnAanstelling : Bool
  /-- Lid 6: de deugdelijkheid is even afdoende gewaarborgd als in het openbaar onderwijs. -/
  evenAfdoende : Bool
  deriving DecidableEq, Repr

/-- Art. 23 lid 5 en 6. Leermiddelen en aanstelling staan alleen in lid 6, over lager onderwijs. Dat het woord "met name"
de vrijheid ook elders laat meewegen, is een ruimere lezing. -/
@[artikel "23" 5, artikel "23" 6]
def art23_lid5_6_toegestaan (e : Deugdelijkheidseis) : Bool :=
  Wetsterm.regelen.toegestaan e.grondslag && (!e.bijzonderOnderwijs || e.eerbiedigtRichting) &&
    (!e.algemeenVormendLager || (e.evenAfdoende && (!e.bijzonderOnderwijs || e.eerbiedigtLeermiddelenEnAanstelling)))

/-- De onderwijssoorten die lid 7 onderscheidt. -/
@[artikel "23" 7]
inductive Onderwijssoort where
  | algemeenVormendLager | algemeenVormendMiddelbaar | voorbereidendHoger
  /-- Beroepsonderwijs, hoger onderwijs en alles wat lid 7 niet noemt. -/
  | overig
  deriving DecidableEq, Repr

/-- Wat het bijzonder onderwijs aan bekostiging kan verwachten. -/
@[artikel "23" 7]
inductive Bekostiging where
  /-- "naar dezelfde maatstaf als het openbaar onderwijs" -/
  | gelijkeMaatstaf
  /-- De wet stelt de voorwaarden vast; gelijke bedragen zijn niet voorgeschreven. -/
  | volgensWettelijkeVoorwaarden
  | nietGenoemd
  deriving DecidableEq, Repr

/-- Art. 23 lid 7: de aanspraak op bekostiging van bijzonder onderwijs. -/
@[artikel "23" 7]
def art23_lid7_bekostiging : Onderwijssoort → Bekostiging
  | .algemeenVormendLager => .gelijkeMaatstaf
  | .algemeenVormendMiddelbaar | .voorbereidendHoger => .volgensWettelijkeVoorwaarden
  | .overig => .nietGenoemd

/-- Art. 23 lid 7, eerste zin: het bedrag voor een bijzondere basisschool. `maatstaf` geeft per aantal leerlingen het bedrag
voor een openbare school. Wie niet aan de voorwaarden voldoet, ontleent niets aan dit lid. -/
@[artikel "23" 7]
def art23_lid7_bedrag (maatstaf : Nat → Nat) (leerlingen : Nat) (voldoetAanVoorwaarden : Bool) : Option Nat :=
  if voldoetAanVoorwaarden then some (maatstaf leerlingen) else none

vereist WetOpHetPrimairOnderwijs art "69" voor art23_lid7_bedrag omdat "bekostiging van openbare en bijzondere scholen"

/-- Financiële gelijkstelling: twee bijzondere basisscholen met evenveel leerlingen krijgen hetzelfde als een openbare, wat
hun richting ook is. -/
theorem art23_lid7_gelijk (maatstaf : Nat → Nat) (n : Nat) : art23_lid7_bedrag maatstaf n true = some (maatstaf n) := rfl

/-- Art. 23 lid 8: "De regering doet jaarlijks van de staat van het onderwijs verslag aan de Staten-Generaal." Is er in elk
jaar van `van` tot en met `tot` een verslag? -/
@[artikel "23" 8]
def art23_lid8_nageleefd (verslagjaren : List Nat) (van tot : Nat) : Bool :=
  (List.range' van (tot + 1 - van)).all (verslagjaren.contains ·)

example : art23_lid8_nageleefd [2021, 2023] 2021 2023 = false := by decide

end Wetgeving.Grondwet
