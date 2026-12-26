import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Artikelnummer
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Strafmaat

/-!
# Wetboek van Strafrecht, Boek 1, titel I: rechtsmacht (art. 2–8d en 86b)

Bron: BWBR0001854, toestand 17 december 2026.
<https://wetten.overheid.nl/BWBR0001854/2026-12-17>

`Zaak.gronden` geeft alle artikelen waarop de Nederlandse strafwet van toepassing is. Art. 1 staat in
`Boek1/Straffen.lean`. Of een feit in een ander land strafbaar is, is invoer.
-/

namespace Wetgeving.WetboekVanStrafrecht

/-- Het feit, met de eigenschappen waar titel I naar kijkt. -/
structure Feit where
  artikel : Artikelnr
  soort : Feitsoort := .misdrijf
  straf : Strafbedreiging
  /-- Voor art. 131–134 en 189: het misdrijf waarop het feit slaat, hoort bij art. 4 onder a. -/
  slaatOpMisdrijfTegenStaat : Bool := false
  /-- Art. 8b lid 3: een terroristisch misdrijf (art. 83) of de voorbereiding of vergemakkelijking daarvan (art. 83b). -/
  terroristisch : Bool := false
  deriving DecidableEq, Repr

/-- Waar het feit is begaan. -/
inductive Pleegplaats where
  | nederland
  /-- Buiten Nederland aan boord van een Nederlands vaartuig of luchtvaartuig. -/
  | nederlandsVaartuigOfLuchtvaartuig
  /-- Elders; `strafbaar`: de wet van dat land stelt er straf op. -/
  | buitenland (strafbaar : Bool)
  deriving DecidableEq, Repr

/-- Art. 86b: een vaste woon- of verblijfplaats in Nederland, voor titel I: vijf jaar of langer onafgebroken rechtmatig
verblijf. Het verblijf telt hier in volle jaren. -/
@[artikel "86b"]
def art86b_vasteVerblijfplaats (onafgebrokenRechtmatigVerblijfJaren : Nat) : Bool :=
  decide (5 ≤ onafgebrokenRechtmatigVerblijfJaren)

/-- De verdachte. -/
structure Verdachte where
  /-- Nederlander toen het feit werd gepleegd. -/
  nederlander : Bool := false
  /-- Art. 7 lid 3: pas na het feit Nederlander geworden. -/
  nederlanderGeworden : Bool := false
  /-- Onafgebroken rechtmatig verblijf in Nederland, in jaren (art. 86b). -/
  verblijfJaren : Nat := 0
  nederlandseAmbtenaar : Bool := false
  /-- Schipper of opvarende van een Nederlands vaartuig (art. 8a). -/
  schipperOfOpvarende : Bool := false
  bevindtZichInNederland : Bool := false
  deriving DecidableEq, Repr

/-- Tegen wie of wat het feit is gericht. -/
inductive Doelwit where
  | nederlander
  /-- Een vreemdeling, met zijn onafgebroken rechtmatig verblijf in Nederland in jaren (art. 5 lid 2). -/
  | vreemdeling (verblijfJaren : Nat)
  | nederlandseAmbtenaar
  | nederlandsVoertuigOfVaartuig
  /-- Een Nederlandse overheidsinstelling (art. 4 onder d). -/
  | nederlandseOverheidsinstelling
  | overig
  deriving DecidableEq, Repr

/-- Hoe de vervolging naar Nederland kwam (art. 8b en 8c). -/
inductive Overname where
  | geen
  /-- Art. 8b lid 1: van een vreemde staat, op grond van een verdrag. -/
  | vanStaatOpVerdrag
  /-- Art. 8b lid 2: op verzoek van het openbaar ministerie van Bonaire, Sint Eustatius en Saba. -/
  | vanBES
  /-- Art. 8b lid 4: op verzoek van een internationaal gerecht. -/
  | vanInternationaalGerecht
  /-- Uitlevering is ontoelaatbaar verklaard, afgewezen of geweigerd. `ookGeenVervolgingHier`: op een grond die ook
  vervolging in Nederland uitsluit (art. 8c onder a). -/
  | uitleveringGeweigerd (ookGeenVervolgingHier : Bool)
  /-- Art. 8c onder b: uitlevering kan niet omdat er geen verdrag is. -/
  | geenVerdrag
  deriving DecidableEq, Repr

/-- Alles wat titel I wil weten. -/
structure Zaak where
  feit : Feit
  plaats : Pleegplaats
  verdachte : Verdachte := {}
  doelwit : Doelwit := .overig
  overname : Overname := .geen
  /-- Art. 6: een aangewezen verdrag of besluit verplicht tot rechtsmacht over dit feit. -/
  verdragVerplicht : Bool := false
  /-- Art. 7 lid 2 onder b: het feit is gericht tegen de rechtspleging van het Internationaal Strafhof. -/
  tegenStrafhof : Bool := false
  /-- Art. 7 lid 2 onder d: genitale verminking van een meisje onder de achttien. -/
  genitaleVerminkingMinderjarige : Bool := false
  deriving DecidableEq, Repr

/-- Begaan buiten Nederland, waar dan ook. -/
def Zaak.buitenNederland (z : Zaak) : Bool := z.plaats != .nederland

/-- Op het feit staat straf volgens de wet van het land waar het is begaan. Aan boord van een Nederlands vaartuig buiten
Nederland speelt dit niet: dan geldt art. 3 al. -/
def Zaak.strafbaarTerPlaatse (z : Zaak) : Bool := z.plaats == .buitenland true

/-- Art. 2: in Nederland begaan. -/
@[artikel "2"]
def art2_toepasselijk (z : Zaak) : Bool := z.plaats == .nederland

/-- Art. 3: buiten Nederland aan boord van een Nederlands vaartuig of luchtvaartuig. -/
@[artikel "3"]
def art3_toepasselijk (z : Zaak) : Bool := z.plaats == .nederlandsVaartuigOfLuchtvaartuig

/-- Art. 4 onder a: misdrijven tegen de staat en de Koning, sinds 15 mei 2025 ook spionage (art. 98d). -/
@[artikel "4"]
def art4_a : Opsomming := srs!"92 t/m 96, 97a, 98 t/m 98d, 105, 108 t/m 110"

/-- Art. 4 onder c: munten, zegels en merken. -/
@[artikel "4"]
def art4_c : Opsomming := srs!"208 t/m 214, 216 t/m 223"

/-- Art. 4: ieder die zich buiten Nederland aan een van deze feiten schuldig maakt, ook als het feit daar niet strafbaar
is. -/
@[artikel "4"]
def art4_toepasselijk (z : Zaak) : Bool :=
  let a := z.feit.artikel
  z.buitenNederland && (art4_a.bevat a ||
    (srs!"131 t/m 134, 189".bevat a && z.feit.slaatOpMisdrijfTegenStaat) || art4_c.bevat a ||
    (srs!"225 t/m 227b, 232".bevat a && z.doelwit == .nederlandseOverheidsinstelling) ||
    srs!"381 t/m 385b, 409, 410, 446a".bevat a || a == sr!"207a")

/-- Art. 5: een misdrijf tegen een Nederlander, ambtenaar of vaartuig, als er acht jaar of meer op staat en het ter
plaatse strafbaar is. Een vreemdeling die hier vast verblijft, telt als Nederlander (lid 2). -/
@[artikel "5" 1, artikel "5" 2]
def art5_toepasselijk (z : Zaak) : Bool :=
  z.buitenNederland && z.feit.soort == .misdrijf && z.feit.straf.jarenOfMeer 8 && z.strafbaarTerPlaatse &&
    match z.doelwit with
    | .nederlander | .nederlandseAmbtenaar | .nederlandsVoertuigOfVaartuig => true
    | .vreemdeling j => art86b_vasteVerblijfplaats j
    | _ => false

/-- Art. 6: een aangewezen verdrag of besluit verplicht tot rechtsmacht. De aanwijzing staat in een algemene maatregel
van bestuur, het Besluit internationale verplichtingen extraterritoriale rechtsmacht. -/
@[artikel "6" 1, artikel "6" 2]
def art6_toepasselijk (z : Zaak) : Bool := z.buitenNederland && z.verdragVerplicht

/-- Art. 7 lid 2: misdrijven waarvoor een Nederlander ook terechtstaat als het feit ter plaatse niet strafbaar is, met
de letter van het lid. -/
@[artikel "7" 2]
def art7_lid2_onderdeel (z : Zaak) : Option Char :=
  let a := z.feit.artikel
  if TitelBoek2.I.artikelen.bevat a || TitelBoek2.II.artikelen.bevat a ||
      srs!"192a t/m 192c, 197a t/m 197c, 206, 237, 272, 273".bevat a then some 'a'
  else if srs!"177, 178, 179, 180, 189, 200, 207a, 285a, 361".bevat a && z.tegenStrafhof then some 'b'
  else if srs!"240 t/m 243, 245 t/m 253".bevat a then some 'c'
  else if srs!"300 t/m 303".bevat a && z.genitaleVerminkingMinderjarige then some 'd'
  else if a == sr!"284" then some 'e'
  else none

/-- Art. 7: de Nederlander die buiten Nederland een misdrijf begaat. Lid 1 eist strafbaarheid ter plaatse, lid 2 niet.
Lid 3 stelt gelijk wie hier vast verblijft, en wie na het feit Nederlander werd; voor die laatste geldt lid 2 onder a
niet. -/
@[artikel "7" 1, artikel "7" 2, artikel "7" 3]
def art7_toepasselijk (z : Zaak) : Bool :=
  let v := z.verdachte
  let lid1 := z.feit.soort == .misdrijf && z.strafbaarTerPlaatse
  let ond := art7_lid2_onderdeel z
  z.buitenNederland &&
    (((v.nederlander || art86b_vasteVerblijfplaats v.verblijfJaren) && (lid1 || ond.isSome)) ||
      (v.nederlanderGeworden && (lid1 || ond.any (· != 'a'))))

/-- Art. 8: de Nederlandse ambtenaar die buiten Nederland een ambtsmisdrijf begaat (titel XXVIII). -/
@[artikel "8"]
def art8_toepasselijk (z : Zaak) : Bool :=
  z.buitenNederland && z.verdachte.nederlandseAmbtenaar && TitelBoek2.XXVIII.artikelen.bevat z.feit.artikel

/-- Art. 8a: schipper en opvarenden van een Nederlands vaartuig, ook buiten boord. -/
@[artikel "8a"]
def art8a_toepasselijk (z : Zaak) : Bool :=
  z.buitenNederland && z.verdachte.schipperOfOpvarende &&
    (TitelBoek2.XXIX.artikelen.bevat z.feit.artikel || TitelBoek3.IX.artikelen.bevat z.feit.artikel)

/-- Art. 8b: Nederland heeft de vervolging overgenomen, of uitlevering voor een terroristisch misdrijf gaat niet door. -/
@[artikel "8b" 1, artikel "8b" 2, artikel "8b" 3, artikel "8b" 4]
def art8b_toepasselijk (z : Zaak) : Bool :=
  match z.overname with
  | .vanStaatOpVerdrag | .vanBES | .vanInternationaalGerecht => true
  | .uitleveringGeweigerd _ => z.feit.terroristisch
  | _ => false

/-- Art. 8c: de vreemdeling die in Nederland is, bij een misdrijf waarop acht jaar of meer staat en waarvoor uitlevering
is geweigerd (a) of zonder verdrag niet kan (b). Interpretatiekeuze: "voor zover op het feit door de wet van het land …
straf is gesteld" hoort alleen bij onder b. Slaat het op beide, dan geldt de eis ook na een geweigerde uitlevering. -/
@[artikel "8c"]
def art8c_toepasselijk (z : Zaak) : Bool :=
  z.buitenNederland && !z.verdachte.nederlander && z.verdachte.bevindtZichInNederland && z.feit.soort == .misdrijf &&
    z.feit.straf.jarenOfMeer 8 &&
    match z.overname with
    | .uitleveringGeweigerd ookHierNiet => !ookHierNiet
    | .geenVerdrag => z.strafbaarTerPlaatse
    | _ => false

/-- De artikelen die rechtsmacht geven. -/
def Zaak.gronden (z : Zaak) : List Artikelnr :=
  [(sr!"2", art2_toepasselijk z), (sr!"3", art3_toepasselijk z), (sr!"4", art4_toepasselijk z),
   (sr!"5", art5_toepasselijk z), (sr!"6", art6_toepasselijk z), (sr!"7", art7_toepasselijk z),
   (sr!"8", art8_toepasselijk z), (sr!"8a", art8a_toepasselijk z), (sr!"8b", art8b_toepasselijk z),
   (sr!"8c", art8c_toepasselijk z)].filterMap fun (a, b) => if b then some a else none

/-- Art. 8d: is de Nederlandse strafwet toepasselijk? Het volkenrecht kan haar beperken, bijvoorbeeld door immuniteit. -/
@[artikel "8d"]
def Zaak.strafwetToepasselijk (z : Zaak) (volkenrechtelijkeUitzondering : Bool := false) : Bool :=
  !z.gronden.isEmpty && !volkenrechtelijkeUitzondering

/-- Het volkenrecht gaat altijd voor, ook bij een feit in Nederland. -/
theorem art8d_volkenrecht (z : Zaak) : z.strafwetToepasselijk true = false := by simp [Zaak.strafwetToepasselijk]

/-- Voorbeeld: een vreemdeling pleegt in het buitenland een feit van acht jaar tegen een andere vreemdeling. -/
def voorbeeldBuitenland (verblijfSlachtoffer : Nat) (strafbaar : Bool) : Zaak where
  feit := { artikel := sr!"302", straf := gevangenisOfBoete (jaar 8) .vijfde }
  plaats := .buitenland strafbaar
  doelwit := .vreemdeling verblijfSlachtoffer

/-- Vier jaar verblijf in Nederland beschermt niet, vijf jaar wel, en alleen als het feit ook daar strafbaar is. -/
example : (voorbeeldBuitenland 4 true).strafwetToepasselijk = false ∧ (voorbeeldBuitenland 5 true).gronden = [sr!"5"] ∧
    (voorbeeldBuitenland 5 false).strafwetToepasselijk = false := by decide

/-- **Wie na het feit Nederlander wordt, valt buiten art. 7 lid 2 onder a.** Een staatsgevaarlijk misdrijf dat ter
plaatse niet strafbaar is, levert voor hem alleen rechtsmacht op als art. 4 het noemt. Art. 97b noemt het niet. -/
theorem art7_lid3_laterNederlander :
    let z (v : Verdachte) : Zaak :=
      { feit := { artikel := sr!"97b", straf := gevangenisOfBoete (jaar 10) .vijfde }, plaats := .buitenland false
        verdachte := v }
    (z { nederlander := true }).gronden = [sr!"7"] ∧ (z { nederlanderGeworden := true }).gronden = [] := by decide

/-- **Een Nederlander is overal ter wereld strafbaar voor verkrachting en kindermisbruik, maar niet voor de overige seksuele misdrijven.**
Een kindersekspop (art. 253a), misbruik van naaktbeelden (art. 254ba) en seks met dieren (art. 254c en 254d) staan niet in art. 7 lid 2
onder c. Daarvoor moet het feit ook ter plaatse strafbaar zijn. -/
theorem art7_lid2_c_grens :
    let z (a : Artikelnr) : Zaak :=
      { feit := { artikel := a, straf := gevangenisOfBoete (jaar 4) .vijfde }, plaats := .buitenland false
        verdachte := { nederlander := true } }
    ([sr!"240", sr!"243", sr!"245", sr!"250", sr!"250a", sr!"252", sr!"253"].all fun a => (z a).gronden == [sr!"7"]) = true ∧
    ([sr!"253a", sr!"254ba", sr!"254c", sr!"254d"].all fun a => (z a).gronden.isEmpty) = true := by decide

/-- **Wie vanuit het buitenland voor een vreemde mogendheid tegen Nederland spioneert, is hier strafbaar**, ook als vreemdeling en ook als het
daar mag. -/
theorem art4_spionage :
    ({ feit := { artikel := sr!"98d", straf := gevangenisOfBoete (jaar 8) .vijfde }, plaats := .buitenland false } : Zaak).gronden =
      [sr!"4"] := by decide

end Wetgeving.WetboekVanStrafrecht
