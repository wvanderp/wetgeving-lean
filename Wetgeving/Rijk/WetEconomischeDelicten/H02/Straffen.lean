import Wetgeving.Rijk.WetEconomischeDelicten.H01.Delicten
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Begrippen
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Maatregelen
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.Beslagbeheer

/-!
# Wet op de economische delicten, titel II: straffen en maatregelen

Bron: BWBR0002063, toestand 2024-01-01_0, geldend op 9 februari 2024. Art. 5–9. Duur in maanden.
-/

namespace Wetgeving.WetEconomischeDelicten

open Wetgeving.WetboekVanStrafrecht

/-- Art. 5: alleen de straffen en maatregelen van deze wet, tenzij een wet anders bepaalt. Het gaat om
"voorzieningen met de strekking van straf of tuchtmaatregel". -/
@[artikel "5"]
def art5_toegestaan (strekkingStrafOfTucht volgensDezeWet bijWetAndersBepaald : Bool) : Bool :=
  !strekkingStrafOfTucht || volgensDezeWet || bijWetAndersBepaald

/-! ## Art. 6: de hoofdstraffen -/

/-- Een strafmaximum van art. 6. Bij lid 1 is ook een taakstraf mogelijk. -/
structure Strafmaximum where
  vrijheidsstraf : Hoofdstraf
  maanden : Nat
  geldboete : Boetecategorie
  deriving DecidableEq, Repr

/-- Hoort de categorie bij art. 1 onder 1° of art. 1a onder 1°? -/
def Categorie.zwaarste (c : Categorie) : Bool := c == .art1 .onder1 || c == .art1a .onder1

/-- Art. 6 lid 1 onder 1°–5°. Onder 3° (gewoonte) geldt alleen voor de misdrijven van onder 2°. -/
@[artikel "6" 1]
def art6_lid1 (c : Categorie) (opzettelijk gewoonte : Bool) (gekenmerktAlsMisdrijf : Bool := false) :
    Strafmaximum :=
  match art2_feitsoort c opzettelijk gekenmerktAlsMisdrijf, c.zwaarste with
  | .misdrijf, true => ⟨.gevangenisstraf, 72, .vijfde⟩
  | .misdrijf, false =>
      if gewoonte then ⟨.gevangenisstraf, 48, .vijfde⟩ else ⟨.gevangenisstraf, 24, .vierde⟩
  | .overtreding, true => ⟨.hechtenis, 12, .vierde⟩
  | .overtreding, false => ⟨.hechtenis, 6, .vierde⟩

/-- Art. 6 lid 1, slot: de naast hogere categorie als de waarde van de goederen hoger is dan een vierde
van het maximum. De zesde categorie heeft geen hogere. -/
@[artikel "6" 1]
def art6_lid1_boete (s : Strafmaximum) (waardeGoederen : Nat) : Boetecategorie :=
  if art23_lid4_bedrag s.geldboete < 4 * waardeGoederen then s.geldboete.volgende.getD s.geldboete
  else s.geldboete

/-- Art. 6 lid 1, slot, met art. 23 lid 7 Wetboek van Strafrecht: voor een rechtspersoon kan daarna nog een
categorie bij, als de boete anders niet passend is (`passend`). Het bedrag in euro. -/
@[artikel "6" 1]
def art6_lid1_boeteRechtspersoon (s : Strafmaximum) (waardeGoederen : Nat) (passend : Bool)
    (jaaromzet : Nat) : Nat :=
  art23_lid7_maximum (art6_lid1_boete s waardeGoederen) passend jaaromzet

/-- Zelfs de lichtste straf van lid 1 is zwaarder dan APV 6:1 lid 1 (drie maanden hechtenis of een boete van
de tweede categorie). -/
theorem art6_zwaarderDanGemeentelijkeStraf (c : Categorie) (o g k : Bool) :
    3 < (art6_lid1 c o g k).maanden ∧
      Boetecategorie.nummer .tweede < (art6_lid1 c o g k).geldboete.nummer := by
  rcases c with c | c <;> cases c <;> cases o <;> cases g <;> cases k <;> decide

/-- Opzet verlaagt de straf nooit. -/
theorem art6_lid1_opzetNietLichter (c : Categorie) (g k : Bool) :
    (art6_lid1 c false g k).maanden ≤ (art6_lid1 c true g k).maanden := by
  rcases c with c | c <;> cases c <;> cases g <;> cases k <;> decide

/-- Lid 3: de lichte gevallen. Bij de Distributiewet alleen voorschriften krachtens art. 15 lid 2. -/
@[artikel "6" 3]
def art6_lid3_bepalingen : List Vermelding := [
    .van .distributiewet bepalingen!"15 lid 2",
    .van .omgevingswet
      bepalingen!"10.2; 10.3; 10.6 t/m 10.10a; 10.10c t/m 10.10h; 10.13 t/m 10.15; 10.16 lid 1,2; 10.17; \
      10.18; 10.19 lid 1,2; 10.19a; 10.20; 10.21 lid 1; 10.21a; 10.24; 10.25; 10.27 lid 1,2"]

/-- Lid 3: valt het voorschrift onder de lichte gevallen? -/
@[artikel "6" 3]
def art6_lid3_geldt (v : Voorschrift) : Bool :=
  (v.wet != .distributiewet || v.krachtens) &&
    art6_lid3_bepalingen.any fun m => !(m.treffers v).isEmpty

/-- Lid 3: twee maanden hechtenis of een boete van de eerste categorie. -/
@[artikel "6" 3]
def art6_lid3_maximum : Strafmaximum := ⟨.hechtenis, 2, .eerste⟩

/-- Lid 4: voorschriften over chemische en biologische wapens en explosieven. -/
@[artikel "6" 4]
def art6_lid4_bepalingen : List Vermelding := [
    .van .uitvoeringswetVerdragChemischeWapens bepalingen!"2; 3 lid 1",
    .van .wetPrecursorenVoorExplosieven bepalingen!"3 lid 1",
    .van .uitvoeringswetVerdragBiologischeWapens bepalingen!"2 lid 1,3; 3; 4"]

/-- Lid 4: het doel van de dader: een terroristisch oogmerk (art. 83a Wetboek van Strafrecht), of een terroristisch
misdrijf (art. 83) voorbereiden of gemakkelijk maken. -/
@[artikel "6" 4]
inductive Art6_Lid4_Doel where
  | oogmerk (o : Oogmerk)
  | voorbereiding (misdrijf : Wetsplaats) (o : Oogmerk)
  deriving DecidableEq, Repr

/-- Lid 4: is het doel terroristisch? -/
@[artikel "6" 4]
def Art6_Lid4_Doel.terroristisch : Art6_Lid4_Doel → Bool
  | .oogmerk o => o.terroristisch
  | .voorbereiding m o => terroristischMisdrijf m o

/-- Lid 4: opzettelijk begaan met een terroristisch doel. -/
@[artikel "6" 4]
def art6_lid4_geldt (v : Voorschrift) (opzettelijk terroristischDoel : Bool) : Bool :=
  opzettelijk && terroristischDoel && art6_lid4_bepalingen.any fun m => !(m.treffers v).isEmpty

/-- Lid 4 met het doel zelf. -/
@[artikel "6" 4]
def art6_lid4_bijDoel (v : Voorschrift) (opzettelijk : Bool) (doel : Option Art6_Lid4_Doel) : Bool :=
  art6_lid4_geldt v opzettelijk (doel.any (·.terroristisch))

/-- Lid 4: acht jaar gevangenisstraf of een boete van de vijfde categorie. -/
@[artikel "6" 4]
def art6_lid4_maximum : Strafmaximum := ⟨.gevangenisstraf, 96, .vijfde⟩

/-- Art. 6 leden 1, 3 en 4 samen: het strafmaximum voor overtreding van een voorschrift. `none`: geen
economisch delict. -/
@[artikel "6"]
def art6_maximum (v : Voorschrift) (opzettelijk gewoonte terroristischOogmerk : Bool)
    (gekenmerktAlsMisdrijf : Bool := false) : Option Strafmaximum :=
  v.categorieen.head?.map fun c =>
    if art6_lid4_geldt v opzettelijk terroristischOogmerk then art6_lid4_maximum
    else if art6_lid3_geldt v then art6_lid3_maximum
    else if art2_lid2_altijdOvertreding v false then art6_lid1 c false gewoonte
    else art6_lid1 c opzettelijk gewoonte gekenmerktAlsMisdrijf

/-- **Lid 3 noemt twee artikelen die geen economisch delict zijn.** De gedoogplichten van Omgevingswet
10.10a en 10.21a staan wel in art. 6 lid 3, maar niet in art. 1a. -/
theorem art6_lid3_nietInArt1a (n : Nummer) (h : n = nr!"10.10a" ∨ n = nr!"10.21a") :
    art6_lid3_geldt { wet := .omgevingswet, artikel := n } = true ∧
    ({ wet := .omgevingswet, artikel := n } : Voorschrift).vindplaatsen = [] := by
  rcases h with rfl | rfl <;> decide +kernel

/-- Gifgas ontwikkelen (art. 2 Uitvoeringswet verdrag chemische wapens): zes jaar, met een terroristisch
oogmerk acht. Een gedoogplicht van de Omgevingswet niet nakomen: twee maanden. -/
example :
    let gas : Voorschrift := { wet := .uitvoeringswetVerdragChemischeWapens, artikel := nr!"2" }
    art6_maximum gas true false false = some ⟨.gevangenisstraf, 72, .vijfde⟩ ∧
    art6_maximum gas true false true = some art6_lid4_maximum ∧
    art6_maximum { wet := .omgevingswet, artikel := nr!"10.3" } true false false =
      some art6_lid3_maximum := by decide +kernel

/-- Een uitweg maken zonder vergunning, met een verbod in het belang van de verkeersveiligheid: categorie
1°. Opzettelijk is dat een misdrijf met ten hoogste zes jaar. -/
example : art1a_lokaleVergunning true true [.veiligheid, .ander] = some .onder1 ∧
    art2_feitsoort Art1a_Categorie.onder1 true = .misdrijf ∧
    art6_lid1 Art1a_Categorie.onder1 true false = ⟨.gevangenisstraf, 72, .vijfde⟩ := by decide

/-- De boete van de vierde categorie is € 25.750. Bij goederen van meer dan € 6.437,50 schuift zij op naar
de vijfde: € 103.000. -/
example : art6_lid1_boete ⟨.hechtenis, 6, .vierde⟩ 6437 = .vierde ∧
    art6_lid1_boete ⟨.hechtenis, 6, .vierde⟩ 6438 = .vijfde := by decide

/-! ## Art. 7 en 7a: bijkomende straffen -/

/-- Art. 7: de bijkomende straffen. Onderdeel b is vervallen. -/
@[artikel "7"]
inductive Art7_BijkomendeStraf where
  /-- a: ontzetting van rechten van art. 28 lid 1 Wetboek van Strafrecht. -/
  | ontzettingVanRecht (recht : Recht)
  /-- c: gehele of gedeeltelijke stillegging van de onderneming. -/
  | stillegging
  /-- d: verbeurdverklaring van de voorwerpen van art. 33a Wetboek van Strafrecht. -/
  | verbeurdverklaring
  /-- e: verbeurdverklaring van soortgelijke voorwerpen van de onderneming, die met het delict verband
  houden. -/
  | verbeurdverklaringSoortgelijk
  /-- f: ontzetting van rechten of ontzegging van voordelen die de overheid de onderneming toekent. -/
  | ontzeggingVanVoordelen
  /-- g: openbaarmaking van de uitspraak. -/
  | openbaarmaking
  deriving DecidableEq, Repr

/-- Art. 7 onder a en 7a: van de rechten van art. 28 lid 1 Wetboek van Strafrecht komen 1°, 2°, 4° en 5° in
aanmerking, en 3° (het kiesrecht) alleen bij een misdrijf van art. 6 lid 4. -/
@[artikel "7", artikel "7a"]
def Art7_BijkomendeStraf.toegestaan (misdrijfVanArt6Lid4 : Bool) : Art7_BijkomendeStraf → Bool
  | .ontzettingVanRecht r => r != .kiesrecht || misdrijfVanArt6Lid4
  | _ => true

/-- Art. 7 onder d: verbeurdverklaring volgt art. 33a Wetboek van Strafrecht. Onder e voegt soortgelijke voorwerpen toe die
bij de onderneming horen en met het delict verband houden, ook zonder band met het feit zelf. -/
@[artikel "7"]
def art7_verbeurdverklaring (veroordeeld : Bool) (band : Option Voorwerpband) (e : Eigenaar)
    (soortgelijkVanOndernemingInVerband : Bool) : Bool :=
  band.any (fun b => art33a_vatbaar veroordeeld b e) || (veroordeeld && soortgelijkVanOndernemingInVerband)

/-- De opgelegde hoofdstraf, voor zover art. 7 onder a daarnaar kijkt. -/
inductive OpgelegdeHoofdstraf where
  | vrijheidsstraf (maanden : Nat)
  | alleenGeldboete
  /-- Een taakstraf zonder vrijheidsstraf. -/
  | taakstraf
  deriving DecidableEq, Repr

/-- Art. 7 onder a: de kortste en langste duur van de ontzetting. Bij een vrijheidsstraf komt daar de duur
van die straf bij. Voor een taakstraf noemt de wet geen duur. -/
@[artikel "7"]
def art7_a_duur : OpgelegdeHoofdstraf → Option (Nat × Nat)
  | .vrijheidsstraf m => some (m + 6, m + 72)
  | .alleenGeldboete => some (6, 72)
  | .taakstraf => none

/-- Art. 7 onder c en f: de langste duur van een stillegging (een jaar) en een ontzegging (twee jaar). -/
@[artikel "7"]
def art7_maximumMaanden : Art7_BijkomendeStraf → Option Nat
  | .stillegging => some 12
  | .ontzeggingVanVoordelen => some 24
  | _ => none

/-! ## Art. 8, 8a en 9: maatregelen -/

/-- Art. 8 onder d: wanneer de kosten van vernietiging verhaald kunnen worden. Steeds gaat het om voorwerpen
die ernstig gevaar opleveren voor de leefomgeving of de volksgezondheid. -/
@[artikel "8"]
inductive Art8_VernietigingGrond where
  /-- 1°: onttrekking aan het verkeer is opgelegd (art. 36b lid 1 Wetboek van Strafrecht). -/
  | onttrekkingOpgelegd (bij : OnttrekkingBij)
  /-- 2°: onttrekking had gekund, maar de veroordeelde deed afstand; `gevolg`: wat er daarna met het voorwerp gebeurt (art. 116 lid 2 Wetboek
  van Strafvordering). -/
  | afstandGedaan (gevolg : WetboekVanStrafvordering.Afstandsgevolg)
  /-- 3°: machtiging (art. 117 lid 1 Wetboek van Strafvordering); `verbodenBezit`: het ongecontroleerde bezit is in strijd met de wet of het
  algemeen belang. -/
  | machtigingVerleend (machtiging : WetboekVanStrafvordering.Beschikking117) (verbodenBezit : Bool)
  deriving DecidableEq, Repr

/-- Art. 8: de maatregelen. -/
@[artikel "8"]
inductive Art8_Maatregel where
  /-- a: een maatregel uit titel IIA van Boek 1 Wetboek van Strafrecht. -/
  | uitWetboekVanStrafrecht
  /-- b: onderbewindstelling van de onderneming waarin het delict is begaan. -/
  | onderbewindstelling
  /-- c: verrichten wat is nagelaten, tenietdoen wat is verricht en goedmaken. -/
  | herstel
  /-- d: vergoeding van de kosten van vernietiging. -/
  | kostenVernietiging (grond : Art8_VernietigingGrond)
  deriving DecidableEq, Repr

/-- Art. 8 onder d: is de grond vervuld? Onder 2° telt alleen afstand waarna het voorwerp wordt behandeld als onttrokken aan het verkeer (art. 116
lid 2 onder c), onder 3° alleen een machtiging tot vernietigen. -/
@[artikel "8"]
def Art8_VernietigingGrond.vervuld (ernstigGevaar : Bool) : Art8_VernietigingGrond → Bool
  | .onttrekkingOpgelegd bij => ernstigGevaar && bij.mogelijk
  | .afstandGedaan gevolg => ernstigGevaar && gevolg == .alsVerbeurd
  | .machtigingVerleend machtiging verbodenBezit => ernstigGevaar && machtiging == .vernietigen && verbodenBezit

/-- Art. 8 onder b: een onderbewindstelling duurt ten hoogste drie jaar bij een misdrijf en twee bij een
overtreding. -/
@[artikel "8"]
def art8_b_maximumMaanden : Feitsoort → Nat
  | .misdrijf => 36
  | .overtreding => 24

/-- Art. 8 onder c: de veroordeelde betaalt, "voor zover de rechter niet anders bepaalt". -/
@[artikel "8"]
def art8_c_opKostenVeroordeelde (rechterBepaaltAnders : Bool) : Bool := !rechterBepaaltAnders

/-- Art. 8a: de kostenmaatregel vraagt een vordering van het openbaar ministerie en een veroordeling. De
rechter kan een lager bedrag vaststellen dan de kosten, geen hoger. -/
@[artikel "8a"]
def art8a_toegestaan (vorderingOM veroordeeld : Bool) (kosten bedrag : Nat) : Bool :=
  vorderingOM && veroordeeld && decide (bedrag ≤ kosten)

/-- Art. 8a lid 2: de vijfde en zesde volzin van art. 36e lid 5 Wetboek van Strafrecht gelden ook hier: tekort aan
draagkracht kan het bedrag verlagen. -/
@[artikel "8a" 2]
def art8a_lid2_draagkracht (verzoekGemotiveerd ambtshalveOfOpVordering nuEnLaterOntoereikend : Bool) : Bool :=
  art36e_lid5_draagkracht verzoekGemotiveerd ambtshalveOfOpVordering nuEnLaterOntoereikend

/-- Art. 9: de maatregelen onder b, c en d gaan samen met straffen en andere maatregelen. Voor die onder a
geldt het Wetboek van Strafrecht. -/
@[artikel "9"]
def art9_naastAndereSancties : Art8_Maatregel → Bool
  | .uitWetboekVanStrafrecht => false
  | _ => true

/-- Art. 6 lid 2: bijkomende straffen en maatregelen kunnen bij elk economisch delict, ook bij een
overtreding. Lid 3 wijkt daarvan af: bij de lichte gevallen kan alleen de straf van lid 3. -/
@[artikel "6" 2]
def art6_lid2_bijkomendMogelijk (v : Voorschrift) : Bool :=
  !v.categorieen.isEmpty && !art6_lid3_geldt v

end Wetgeving.WetEconomischeDelicten
