import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.Slachtoffer
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek6.Algemeen

/-!
# Wetboek van Strafvordering, Boek 6: terbeschikkingstelling en stelselmatige daders (art. 6:2:16–6:2:21 en 6:6:10–6:6:18)

Art. 6:2:15 geldt nog niet: het staat wel in de tekst van 1 juli 2026, maar zonder datum van inwerkingtreding. De duur van de maatregelen zelf staat in art. 38d–38n Sr.

Bron: BWBR0001903, toestand van 1 juli 2026. Tijden in dagen, een maand is dertig dagen (art. 136).
-/

namespace Wetgeving.WetboekVanStrafvordering

/-- Art. 6:2:16: de minister ziet toe op behandeling, veiligheid en de belangen van slachtoffers. -/
@[artikel "6:2:16"]
def art6_2_16_aanwijzing (belangVeiligheidOfSlachtoffer : Bool) : Bool := belangVeiligheidOfSlachtoffer

/-- Hoe een tbs met verpleging kan eindigen (art. 6:2:17 en 6:2:18). -/
@[artikel "6:2:17" 1, artikel "6:2:17" 2, artikel "6:2:17" 3]
structure TbsBeeindiging where
  /-- Dagen waarin de verpleging voorwaardelijk beëindigd is geweest. -/
  voorwaardelijkSinds : Nat
  /-- Lid 2: met een zorgmachtiging of een machtiging op grond van de Wet zorg en dwang. -/
  zorgmachtiging : Bool := false
  /-- Art. 6:6:10b lid 1: een vreemdeling zonder rechtmatig verblijf die Nederland verlaat. -/
  vreemdelingVertrekt : Bool := false
  deriving DecidableEq, Repr

/-- **Art. 6:2:17 en 6:6:10b: mag de rechter de tbs met verpleging beëindigen?** Pas na minstens een jaar (365 dagen) voorwaardelijke beëindiging, tenzij
met een zorgmachtiging of bij vertrek van een vreemdeling. -/
@[artikel "6:2:17" 1, artikel "6:2:17" 2, artikel "6:6:10b" 1]
def TbsBeeindiging.toegestaan (b : TbsBeeindiging) : Bool := decide (365 ≤ b.voorwaardelijkSinds) || b.zorgmachtiging || b.vreemdelingVertrekt

/-- **Ook wie volgens de rechter genezen is, blijft nog minstens een jaar onder toezicht**: rechtstreeks beëindigen vanuit de kliniek kan niet. -/
theorem TbsBeeindiging.nooitDirect : ({ voorwaardelijkSinds := 0 } : TbsBeeindiging).toegestaan = false := by decide

/-- Art. 6:2:18: de minister kan de tbs van een vreemdeling zonder verblijfsrecht beëindigen, met een passende voorziening in zijn land en na uitzetting;
bezwaar binnen veertien dagen. -/
@[artikel "6:2:18" 1, artikel "6:2:18" 2, artikel "6:2:18" 3, artikel "6:2:18" 4, artikel "6:2:18" 5, artikel "6:2:18" 6]
def art6_2_18_ministerBeeindigt (zonderRechtmatigVerblijf passendeVoorziening uitgezet : Bool) : Bool :=
  zonderRechtmatigVerblijf && passendeVoorziening && uitgezet

/-- Art. 6:6:10b lid 2 en 3: bij terugkeer herleeft de tbs; na drie jaar of meer is weer een nieuw advies nodig (art. 37a lid 3 Sr). -/
@[artikel "6:6:10b" 2, artikel "6:6:10b" 3]
def art6_6_10b_nieuwAdvies (dagenTussenUitzettingEnVordering : Nat) : Bool := decide (3 * 365 ≤ dagenTussenUitzettingEnVordering)

/-- Art. 6:2:19–6:2:21: de inrichting voor stelselmatige daders: de minister kan altijd beëindigen; de laatste fase betalen deelnemende gemeenten. -/
@[artikel "6:2:19" 1, artikel "6:2:19" 2, artikel "6:2:20", artikel "6:2:21"]
def art6_2_19_gemeenteBetaalt (laatsteFase gemeenteNeemtDeel : Bool) : Bool := laatsteFase && gemeenteNeemtDeel

/-! ## Beslissingen van de rechter (art. 6:6:10–6:6:13) -/

/-- Beslissingen over een tbs (art. 6:6:10 lid 1). -/
@[artikel "6:6:10" 1]
inductive TbsBeslissing where
  /-- a -/ | verlengingVoorwaarden (jaren : Nat)
  /-- b -/ | verlengingVerpleging (jaren : Nat)
  /-- c -/ | verlengingMetVoorwaardelijkeBeeindiging (jaren : Nat)
  /-- d -/ | hervatting
  /-- e -/ | alsnogVerpleging
  /-- f -/ | voorwaardenWijzigen
  deriving DecidableEq, Repr

/-- Art. 6:6:10 lid 1: kan de rechter dit beslissen? Bij niet-naleving of als de veiligheid het eist; verlengen met een of twee jaar. -/
@[artikel "6:6:10" 1]
def TbsBeslissing.mogelijk (nietNageleefd veiligheidEist : Bool) (b : TbsBeslissing) : Bool :=
  (nietNageleefd || veiligheidEist) && match b with
    | .verlengingVoorwaarden j | .verlengingVerpleging j | .verlengingMetVoorwaardelijkeBeeindiging j => j == 1 || j == 2
    | _ => true

/-- Art. 6:6:10 lid 1 onder d en e: wordt de betrokkene na deze beslissing verpleegd? Art. 38e lid 2 Sr noemt het bevel onder e. -/
@[artikel "6:6:10" 1]
def TbsBeslissing.metVerpleging : TbsBeslissing → Bool
  | .verlengingVerpleging _ | .hervatting | .alsnogVerpleging => true
  | _ => false

/-- Een verklaring van het slachtoffer als de rechter over voorwaarden beslist (art. 6:6:10 lid 4, 6:6:13 lid 4, 6:6:19 lid 3, 6:6:32 lid 5 en 6:6:37 lid 3),
sinds 2025. Het gaat om het slachtoffer en de personen van art. 51e lid 2, 3, 4, 7 en 8. Dat art. 51e lid 1 alleen bepaalde misdrijven noemt, telt hier niet: deze
leden verwijzen er niet naar. De verklaring gaat alleen over voorwaarden die de belangen van het slachtoffer direct raken. -/
@[artikel "6:6:10" 4, artikel "6:6:13" 4, artikel "6:6:19" 3, artikel "6:6:32" 5, artikel "6:6:37" 3]
def verklaringOverVoorwaarden (s : Spreker) (ontzegd raaktSlachtofferDirect : Bool) : Bool := s.gerechtigd ontzegd && raaktSlachtofferDirect

/-- **Over de duur van een tbs heeft het slachtoffer niets te zeggen**, wel over een contactverbod of een gebiedsverbod. -/
theorem verklaring_nietOverDuur (s : Spreker) (o : Bool) : verklaringOverVoorwaarden s o false = false := by simp [verklaringOverVoorwaarden]

/-- Art. 6:6:10 lid 4 en 6:6:13 lid 4: bij welke beslissing kan het slachtoffer iets zeggen? Bij wijziging van voorwaarden (lid 1 onder f) en bij voorwaardelijke
beëindiging van de verpleging (lid 2). -/
@[artikel "6:6:10" 4, artikel "6:6:13" 4]
def TbsBeslissing.slachtofferKanVerklaren : TbsBeslissing → Bool
  | .voorwaardenWijzigen | .verlengingMetVoorwaardelijkeBeeindiging _ => true
  | _ => false

/-- **Verandert de rechter een voorwaarde tegelijk met een verlenging, dan noemt art. 6:6:10 lid 4 het slachtoffer niet**; verandert hij haar tussentijds, dan
wel. Art. 6:6:19 lid 3 kan dat gat dichten. -/
theorem art6_6_10_verlengingZonderSlachtoffer (j : Nat) : (TbsBeslissing.verlengingVoorwaarden j).slachtofferKanVerklaren = false ∧
    TbsBeslissing.voorwaardenWijzigen.slachtofferKanVerklaren = true := ⟨rfl, rfl⟩

/-- Art. 6:6:10 lid 2 en 3: bij voorwaardelijke beëindiging stelt de rechter voorwaarden; zij kan ook na twaalf maanden onafgebroken proefverlof. -/
@[artikel "6:6:10" 2, artikel "6:6:10" 3]
def art6_6_10_naProefverlof (maandenOnafgebroken : Nat) (tussentijdsVerlengd : Bool) : Bool := decide (12 ≤ maandenOnafgebroken) && !tussentijdsVerlengd

/-- Art. 6:6:10a: tijdelijke opname zonder zijn instemming: zeven weken en eenmaal hoogstens zeven weken erbij. -/
@[artikel "6:6:10a" 1, artikel "6:6:10a" 2, artikel "6:6:10a" 3, artikel "6:6:10a" 4]
def art6_6_10a_toegestaan (weken : Nat) (verlenging : Option Nat) : Bool := decide (weken ≤ 7) && verlenging.all fun v => decide (v ≤ 7)

/-- Een tbs-gestelde kan zo hoogstens veertien weken tijdelijk worden opgenomen. -/
theorem art6_6_10a_maximum (w v : Nat) (h : art6_6_10a_toegestaan w (some v) = true) : w + v ≤ 14 := by
  simp only [art6_6_10a_toegestaan, Bool.and_eq_true, decide_eq_true_eq, Option.all_some] at h
  omega

/-- Een vordering tot verlenging (art. 6:6:11). -/
@[artikel "6:6:11" 1, artikel "6:6:11" 2, artikel "6:6:11" 3]
structure Verlengingsvordering where
  /-- De dag waarop de maatregel zonder verlenging eindigt. -/
  einde : Dag
  ingediend : Dag
  /-- Lid 2: tegelijk met een vordering tot (hervatting van) verpleging. -/
  metVerplegingsvordering : Bool := false
  /-- Lid 3: te laat, maar binnen een redelijke termijn en met bijzondere omstandigheden rond de veiligheid. -/
  bijzondereOmstandigheden : Bool := false
  deriving DecidableEq, Repr

/-- **Art. 6:6:11 lid 1–3: is de vordering op tijd?** Tussen twee en een maand voor het einde; vanaf vier maanden ervoor als ook verpleging wordt gevorderd;
later alleen bij bijzondere omstandigheden, zelfs na het einde (lid 5). -/
@[artikel "6:6:11" 1, artikel "6:6:11" 2, artikel "6:6:11" 3]
def Verlengingsvordering.ontvankelijk (v : Verlengingsvordering) : Bool :=
  if v.einde < v.ingediend + 30 then v.bijzondereOmstandigheden
  else decide (v.einde ≤ v.ingediend + 60) || (v.metVerplegingsvordering && decide (v.einde ≤ v.ingediend + 120))

/-- Art. 6:6:13 lid 1 en 5: het onderzoek binnen twee maanden na de vordering; een maand bij hervatting, alsnog verpleging, voorwaarden of proefverlof. Kon de
betrokkene niet worden gehoord, dan binnen twee maanden nadat dat weer kan. -/
@[artikel "6:6:13" 1, artikel "6:6:13" 5]
def art6_6_13_onderzoekTot (ingediend : Dag) (kort : Bool) : Dag := ingediend + art136_maand (if kort then 1 else 2)

/-- **De rechter kan volgens de wet pas een maand na het einde van de tbs aan de zaak toekomen.** De vordering mag nog een maand voor het einde komen, en dan
heeft hij twee maanden. Art. 6:6:11 lid 4 dekt dat gat: tot een onherroepelijke beslissing blijft de tbs van kracht. -/
theorem art6_6_13_naEinde : ∃ v : Verlengingsvordering, v.ontvankelijk = true ∧ v.bijzondereOmstandigheden = false ∧
    v.einde + 30 = art6_6_13_onderzoekTot v.ingediend false := ⟨{ einde := 130, ingediend := 100 }, by decide⟩

/-- Art. 6:6:11 lid 4: blijft de tbs lopen? Een verlenging telt vanaf het oude einde. -/
@[artikel "6:6:11" 4]
def art6_6_11_vanKracht (einde nu : Dag) (vorderingLoopt : Bool) : Bool := decide (nu < einde) || vorderingLoopt

/-- Art. 6:6:10a lid 3 en 6:6:11 lid 5–9: de rechter-commissaris beslist binnen drie etmalen over voorlopige voortzetting of verpleging; intussen blijft de
betrokkene vast, en hij wordt minstens achteraf gehoord. -/
@[artikel "6:6:10a" 3, artikel "6:6:11" 5, artikel "6:6:11" 6, artikel "6:6:11" 7, artikel "6:6:11" 8, artikel "6:6:11" 9]
def art6_6_11_beslissenBinnenUren : Nat := 3 * 24

/-- Wie adviseert bij een verlenging (art. 6:6:12). -/
@[artikel "6:6:12" 1, artikel "6:6:12" 2, artikel "6:6:12" 3]
inductive Verlengingsadvies where
  /-- Lid 1: het hoofd van de kliniek. -/ | kliniek
  /-- Lid 2: reclassering en een psychiater of psycholoog. -/ | reclasseringEnDeskundige
  /-- Lid 3: twee gedragsdeskundigen van buiten, onder wie een psychiater. -/ | tweeOnafhankelijken
  deriving DecidableEq, Repr

/-- Gaat de totale duur door deze verlenging over een veelvoud van vier jaar heen? In jaren. -/
@[artikel "6:6:12" 3]
def overVierjaargrens (duurTotNu verlenging : Nat) : Bool := decide ((duurTotNu - 1) / 4 < (duurTotNu + verlenging - 1) / 4)

/-- Art. 6:6:12 lid 1–3 en 6: welke adviezen horen bij de vordering? -/
@[artikel "6:6:12" 1, artikel "6:6:12" 2, artikel "6:6:12" 3, artikel "6:6:12" 6]
def art6_6_12_adviezen (verpleegd weigert kortNaBeroep : Bool) (duurTotNu verlenging : Nat) : List Verlengingsadvies :=
  (if verpleegd then (if kortNaBeroep then [] else [.kliniek]) else [.reclasseringEnDeskundige]) ++
    if verpleegd && overVierjaargrens duurTotNu verlenging && !weigert then [.tweeOnafhankelijken] else []

/-- Na twee jaar twee jaar erbij: nog geen advies van buiten; daarna wel, en dan om de vier jaar. -/
example : overVierjaargrens 2 2 = false ∧ overVierjaargrens 4 2 = true ∧ overVierjaargrens 6 2 = false ∧ overVierjaargrens 8 1 = true := by decide

/-- Art. 6:6:12 lid 4 en 5: observatie van hoogstens zeven weken voor dat advies, na horen; ook bij een teruggekeerde vreemdeling na drie jaar. -/
@[artikel "6:6:12" 4, artikel "6:6:12" 5]
def art6_6_12_observatie (weken : Nat) (gehoord : Bool) : Bool := decide (weken ≤ 7) && gehoord

/-- Art. 6:6:13 lid 2, 3, 6 en 7: de betrokkene wordt gehoord, zo nodig thuis; rapporten kunnen hem worden onthouden maar niet zijn arts of advocaat; de
beslissing over voorwaardelijke beëindiging kan hoogstens drie maanden worden aangehouden. -/
@[artikel "6:6:13" 2, artikel "6:6:13" 3, artikel "6:6:13" 6, artikel "6:6:13" 7]
def art6_6_13_zelfInzien (gevaarGeestelijkeGezondheid : Bool) : Bool := !gevaarGeestelijkeGezondheid

/-! ## Stelselmatige daders: tussentijdse beoordeling (art. 6:6:14) -/

/-- Art. 6:6:14: vragen om een tussentijdse beoordeling kan zes maanden na het begin, en daarna telkens zes maanden na de vorige beslissing. Lid 3 verwijst
naar "de in het derde lid bedoelde inlichtingen"; die staan in lid 2. -/
@[artikel "6:6:14" 1, artikel "6:6:14" 2, artikel "6:6:14" 3]
def art6_6_14_verzoekVanaf (begin : Dag) (vorigeBeslissing : Option Dag) : Dag := vorigeBeslissing.getD begin + art136_maand 6

/-- **Een veelpleger kan elk half jaar vragen of hij eruit mag, een tbs-gestelde moet op de verlenging wachten.** In de twee jaar van de maatregel passen
drie verzoeken, een half jaar uit elkaar. -/
theorem art6_6_14_drieVerzoeken (b : Nat) :
    art6_6_14_verzoekVanaf b (some (art6_6_14_verzoekVanaf b (some (art6_6_14_verzoekVanaf b none)))) = (b + 540 : Nat) := by
  show b + 180 + 180 + 180 = b + 540
  omega

/-! ## Beroep (art. 6:6:15–6:6:18) -/

/-- Art. 6:6:15 lid 1: tegen verlenging, (alsnog) verpleging, hervatting, voorwaardelijke beëindiging en de beoordeling van een ISD staat beroep open bij het
gerechtshof Arnhem-Leeuwarden, waar de zaak ook diende. Wijziging van voorwaarden staat er niet bij. -/
@[artikel "6:6:15" 1]
def TbsBeslissing.beroepOpen (b : TbsBeslissing) : Bool := b != .voorwaardenWijzigen

/-- Art. 6:6:15 lid 2–4: binnen veertien dagen, voor de veroordeelde na betekening. -/
@[artikel "6:6:15" 2, artikel "6:6:15" 3, artikel "6:6:15" 4]
def art6_6_15_beroepTot (beslissing betekening : Dag) (doorVeroordeelde : Bool) : Dag := uitersteDag (if doorVeroordeelde then betekening else beslissing) 14

/-- Art. 6:6:16–6:6:18: het hof kan een kansloos beroep na horen zonder nader onderzoek afdoen, en beslist zo spoedig mogelijk; de voorzitter kan de
verpleging voorlopig beëindigen als de rechtbank de verlenging afwees. -/
@[artikel "6:6:16" 1, artikel "6:6:16" 2, artikel "6:6:17", artikel "6:6:18"]
def art6_6_16_voorlopigVrij (rechtbankWeesAf voorzitterBeslist : Bool) : Bool := rechtbankWeesAf && voorzitterBeslist

end Wetgeving.WetboekVanStrafvordering
