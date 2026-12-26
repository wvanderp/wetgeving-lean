import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.Strafbepaling
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.GevaarEnVernieling

/-!
# Wetboek van Strafrecht, Boek 2, titel VII: gemeengevaarlijke misdrijven (art. 157–176c)

Bron: BWBR0001854, toestand 17 december 2026.
<https://wetten.overheid.nl/BWBR0001854/2026-12-17>

De bestanddelen van art. 157, 158, 161–161ter, 161sexies, 161septies, 162 en 163 staan in `GevaarEnVernieling`. Hier staan
de straffen daarvan en de overige artikelen. Bijna elk artikel is een ladder: de straf stijgt met het gevaar en de gevolgen.
Wij kiezen steeds de hoogste vervulde trede.
-/

namespace Wetgeving.WetboekVanStrafrecht

/-- Bij een misdrijf door schuld: dood, levensgevaar (of zwaar letsel) of gemeen gevaar. De bedreigde straffen zijn overal in
deze titel gelijk: zes maanden, een jaar, twee jaar. -/
def schuldstraf : Nat → Strafbedreiging
  | 1 => gevangenisOfBoete (maand 6) .vierde
  | 2 => gevangenisOfBoete (jaar 1) .vierde
  | _ => gevangenisOfBoete (jaar 2) .vierde

/-- Een gedraging met schuldvorm en gevolgen, voor de artikelen zonder eigen feitenlijst. De functie zelf noemt welke
gedraging bedoeld is. -/
structure Gevaarsfeit where
  gedraging : Bool
  schuld : Schuld
  /-- Alleen van belang waar het artikel het woord noemt. -/
  wederrechtelijk : Bool := true
  gevolgen : Gevolgen := {}
  deriving DecidableEq, Repr

/-- Dood, terwijl levensgevaar te duchten was. -/
def Gevolgen.doodNaLevensgevaar (g : Gevolgen) : Bool := g.dood && g.teDuchten.levensgevaar

/-! ## Art. 157–160: brand, ontploffing en overstroming -/

/-- Art. 157 onder 1°: gemeen gevaar voor goederen. -/
@[artikel "157"]
def art157_onder1 : Strafbepaling := strafbaar sr!"157" 0 (gevangenisOfBoete (jaar 12) .vijfde) 1
/-- Art. 157 onder 2°: levensgevaar of gevaar voor zwaar lichamelijk letsel. -/
@[artikel "157"]
def art157_onder2 : Strafbepaling := strafbaar sr!"157" 0 (gevangenisOfBoete (jaar 15) .vijfde) 2
/-- Art. 157 onder 3°: levensgevaar, en iemand is gestorven. -/
@[artikel "157"]
def art157_onder3 : Strafbepaling := strafbaar sr!"157" 0 levenslangOfBoete 3

/-- Art. 157: welk onderdeel geldt? -/
@[artikel "157"]
def art157_toepasselijk (f : Art157_Feiten) : Option Strafbepaling :=
  if f.brandOntploffingOfOverstroming && f.schuld == .opzet then hoogsteTrede
    [(f.gevolgen.doodNaLevensgevaar, art157_onder3),
     (f.gevolgen.teDuchten.levensgevaar || f.gevolgen.teDuchten.zwaarLetselGevaar, art157_onder2),
     (f.gevolgen.teDuchten.gemeenGevaarGoederen, art157_onder1)]
  else none

/-- De ladder is precies bij vervulling van `art157_vervuld` niet leeg. -/
theorem art157_volledig (f : Art157_Feiten) : (art157_toepasselijk f).isSome = art157_vervuld f := by
  rcases f with ⟨b, s, ⟨⟨a, a2, l, z, _, _, _⟩, _, _, _, d, _⟩⟩
  cases b <;> cases s <;> cases a <;> cases l <;> cases z <;> cases d <;> rfl

/-- **Een dode die niemand kon voorzien, verhoogt de straf niet.** Was alleen gevaar voor goederen of zwaar letsel te
duchten, dan blijft het maximum twaalf of vijftien jaar, ook als iemand sterft. -/
theorem art157_doodZonderLevensgevaar :
    art157_toepasselijk ⟨true, .opzet, { teDuchten := { gemeenGevaarGoederen := true }, dood := true }⟩ = some art157_onder1 ∧
    art157_toepasselijk ⟨true, .opzet, { teDuchten := { zwaarLetselGevaar := true }, dood := true }⟩ = some art157_onder2 := by
  decide

/-- Art. 158 onder 1°: gemeen gevaar voor goederen, door schuld. -/
@[artikel "158"]
def art158_onder1 : Strafbepaling := strafbaar sr!"158" 0 (schuldstraf 1) 1
/-- Art. 158 onder 2°: levensgevaar of gevaar voor zwaar letsel. -/
@[artikel "158"]
def art158_onder2 : Strafbepaling := strafbaar sr!"158" 0 (schuldstraf 2) 2
/-- Art. 158 onder 3°: de dood; levensgevaar hoeft niet vast te staan. -/
@[artikel "158"]
def art158_onder3 : Strafbepaling := strafbaar sr!"158" 0 (schuldstraf 3) 3

/-- Art. 158: welk onderdeel geldt? -/
@[artikel "158"]
def art158_toepasselijk (f : Art157_Feiten) : Option Strafbepaling :=
  if f.brandOntploffingOfOverstroming && f.schuld == .schuld then hoogsteTrede
    [(f.gevolgen.dood, art158_onder3),
     (f.gevolgen.ontstaan.levensgevaar || f.gevolgen.ontstaan.zwaarLetselGevaar, art158_onder2),
     (f.gevolgen.ontstaan.gemeenGevaarGoederen, art158_onder1)]
  else none

/-- Art. 159: het blussen van brand tegenwerken. -/
@[artikel "159"]
def art159 : Strafbepaling := strafbaar sr!"159" 0 (gevangenisOfBoete (jaar 6) .vijfde)

/-- Art. 159: opzettelijk, bij of in het vooruitzicht van brand, blusmiddelen wederrechtelijk verbergen of onbruikbaar maken,
of het blussen hinderen. Wederrechtelijkheid hoort in de tekst alleen bij de blusmiddelen. -/
@[artikel "159"]
def art159_vervuld (opzet bijBrand blusmiddelenVerborgenOfOnbruikbaar wederrechtelijk blussingBelemmerd : Bool) : Bool :=
  opzet && bijBrand && ((blusmiddelenVerborgenOfOnbruikbaar && wederrechtelijk) || blussingBelemmerd)

/-- Art. 160: het bestrijden van watersnood tegenwerken. -/
@[artikel "160"]
def art160 : Strafbepaling := strafbaar sr!"160" 0 (gevangenisOfBoete (jaar 6) .vijfde)

/-- Art. 160: opzettelijk, bij of in het vooruitzicht van watersnood, materiaal wederrechtelijk verbergen of onbruikbaar maken,
herstel verijdelen of middelen tegen overstroming tegenwerken. -/
@[artikel "160"]
def art160_vervuld (opzet bijWatersnood materiaalVerborgenOfOnbruikbaar wederrechtelijk herstelVerijdeld
    middelenTegengewerkt : Bool) : Bool :=
  opzet && bijWatersnood && ((materiaalVerborgenOfOnbruikbaar && wederrechtelijk) || herstelVerijdeld || middelenTegengewerkt)

/-! ## Art. 161–161septies: nutswerken, straling en computers -/

/-- Art. 161 onder 1°: gevaar voor een overstroming of gemeen gevaar voor goederen. -/
@[artikel "161"]
def art161_onder1 : Strafbepaling := strafbaar sr!"161" 0 (gevangenisOfBoete (jaar 6) .vijfde) 1
/-- Art. 161 onder 2°: levensgevaar. -/
@[artikel "161"]
def art161_onder2 : Strafbepaling := strafbaar sr!"161" 0 (gevangenisOfBoete (jaar 9) .vijfde) 2
/-- Art. 161 onder 3°: levensgevaar en dood. De bron schrijft "vijften jaren"; gelezen als vijftien. -/
@[artikel "161"]
def art161_onder3 : Strafbepaling := strafbaar sr!"161" 0 (gevangenisOfBoete (jaar 15) .vijfde) 3

/-- Art. 161: welk onderdeel geldt? Gevaar voor een overstroming telt als gevaar voor goederen. -/
@[artikel "161"]
def art161_toepasselijk (f : Aantastingsfeiten) : Option Strafbepaling :=
  if art161_vervuld f then hoogsteTrede
    [(f.gevolgen.doodNaLevensgevaar, art161_onder3), (f.gevolgen.teDuchten.levensgevaar, art161_onder2), (true, art161_onder1)]
  else none

/-- Art. 161bis onder 1°: de stroomlevering is verhinderd of bemoeilijkt. -/
@[artikel "161bis"]
def art161bis_onder1 : Strafbepaling := strafbaar sr!"161bis" 0 (gevangenisOfBoete (jaar 1) .vijfde) 1
/-- Art. 161bis onder 2°: gemeen gevaar voor goederen. -/
@[artikel "161bis"]
def art161bis_onder2 : Strafbepaling := strafbaar sr!"161bis" 0 (gevangenisOfBoete (jaar 6) .vijfde) 2
/-- Art. 161bis onder 3°: levensgevaar. -/
@[artikel "161bis"]
def art161bis_onder3 : Strafbepaling := strafbaar sr!"161bis" 0 (gevangenisOfBoete (jaar 9) .vijfde) 3
/-- Art. 161bis onder 4°: levensgevaar en dood. -/
@[artikel "161bis"]
def art161bis_onder4 : Strafbepaling := strafbaar sr!"161bis" 0 (gevangenisOfBoete (jaar 15) .vijfde) 4

/-- Art. 161bis: welk onderdeel geldt? -/
@[artikel "161bis"]
def art161bis_toepasselijk (f : Aantastingsfeiten) : Option Strafbepaling :=
  if art161bis_vervuld f then hoogsteTrede
    [(f.gevolgen.doodNaLevensgevaar, art161bis_onder4), (f.gevolgen.teDuchten.levensgevaar, art161bis_onder3),
     (f.gevolgen.teDuchten.gemeenGevaarGoederen, art161bis_onder2), (true, art161bis_onder1)]
  else none

/-- Art. 161ter onder 1°: stroomlevering verhinderd of gemeen gevaar voor goederen. -/
@[artikel "161ter"]
def art161ter_onder1 : Strafbepaling := strafbaar sr!"161ter" 0 (schuldstraf 1) 1
/-- Art. 161ter onder 2°: levensgevaar. -/
@[artikel "161ter"]
def art161ter_onder2 : Strafbepaling := strafbaar sr!"161ter" 0 (schuldstraf 2) 2
/-- Art. 161ter onder 3°: de dood. -/
@[artikel "161ter"]
def art161ter_onder3 : Strafbepaling := strafbaar sr!"161ter" 0 (schuldstraf 3) 3

/-- Art. 161ter: welk onderdeel geldt? -/
@[artikel "161ter"]
def art161ter_toepasselijk (f : Aantastingsfeiten) : Option Strafbepaling :=
  if art161ter_vervuld f then hoogsteTrede
    [(f.gevolgen.dood, art161ter_onder3), (f.gevolgen.ontstaan.levensgevaar, art161ter_onder2), (true, art161ter_onder1)]
  else none

/-- Art. 161quater onder 1°: gevaar voor de openbare gezondheid of levensgevaar. -/
@[artikel "161quater"]
def art161quater_onder1 : Strafbepaling := strafbaar sr!"161quater" 0 (gevangenisOfBoete (jaar 15) .vijfde) 1
/-- Art. 161quater onder 2°: levensgevaar en dood. -/
@[artikel "161quater"]
def art161quater_onder2 : Strafbepaling := strafbaar sr!"161quater" 0 levenslangOfBoete 2
/-- Art. 161quinquies onder 1°: hetzelfde door schuld. -/
@[artikel "161quinquies"]
def art161quinquies_onder1 : Strafbepaling := strafbaar sr!"161quinquies" 0 (schuldstraf 2) 1
/-- Art. 161quinquies onder 2°: levensgevaar en dood, door schuld. -/
@[artikel "161quinquies"]
def art161quinquies_onder2 : Strafbepaling := strafbaar sr!"161quinquies" 0 (schuldstraf 3) 2

/-- Kies tussen de eerste trede (gevaar voor de gezondheid of levensgevaar te duchten) en de tweede (levensgevaar en dood). -/
def Gevolgen.gezondheidstrede (g : Gevolgen) (een twee : Strafbepaling) : Option Strafbepaling :=
  hoogsteTrede [(g.doodNaLevensgevaar, twee), (g.teDuchten.openbareGezondheid || g.teDuchten.levensgevaar, een)]

/-- Art. 161quater en 161quinquies: mensen, dieren, planten of goederen blootstellen aan ioniserende stralen, of die, de bodem,
het water of de lucht radioactief besmetten. -/
@[artikel "161quater", artikel "161quinquies"]
def art161quater_toepasselijk (f : Gevaarsfeit) : Option Strafbepaling :=
  match f.gedraging, f.schuld with
  | true, .opzet => f.gevolgen.gezondheidstrede art161quater_onder1 art161quater_onder2
  | true, .schuld => f.gevolgen.gezondheidstrede art161quinquies_onder1 art161quinquies_onder2
  | _, _ => none

/-- Art. 161sexies onder 1°: gemeen gevaar voor goederen of diensten. -/
@[artikel "161sexies"]
def art161sexies_onder1 : Strafbepaling := strafbaar sr!"161sexies" 0 (gevangenisOfBoete (jaar 6) .vijfde) 1
/-- Art. 161sexies onder 2°: levensgevaar. -/
@[artikel "161sexies"]
def art161sexies_onder2 : Strafbepaling := strafbaar sr!"161sexies" 0 (gevangenisOfBoete (jaar 9) .vijfde) 2
/-- Art. 161sexies onder 3°: levensgevaar en dood. -/
@[artikel "161sexies"]
def art161sexies_onder3 : Strafbepaling := strafbaar sr!"161sexies" 0 (gevangenisOfBoete (jaar 15) .vijfde) 3

/-- Art. 161sexies: welk onderdeel geldt? -/
@[artikel "161sexies"]
def art161sexies_toepasselijk (f : Aantastingsfeiten) : Option Strafbepaling :=
  if art161sexies_vervuld f then hoogsteTrede
    [(f.gevolgen.doodNaLevensgevaar, art161sexies_onder3), (f.gevolgen.teDuchten.levensgevaar, art161sexies_onder2),
     (true, art161sexies_onder1)]
  else none

/-- Art. 161septies onder 1°: gegevensverwerking of telecommunicatie verstoord, of gemeen gevaar. -/
@[artikel "161septies"]
def art161septies_onder1 : Strafbepaling := strafbaar sr!"161septies" 0 (schuldstraf 1) 1
/-- Art. 161septies onder 2°: levensgevaar. -/
@[artikel "161septies"]
def art161septies_onder2 : Strafbepaling := strafbaar sr!"161septies" 0 (schuldstraf 2) 2
/-- Art. 161septies onder 3°: de dood. -/
@[artikel "161septies"]
def art161septies_onder3 : Strafbepaling := strafbaar sr!"161septies" 0 (schuldstraf 3) 3

/-- Art. 161septies: welk onderdeel geldt? -/
@[artikel "161septies"]
def art161septies_toepasselijk (f : Aantastingsfeiten) : Option Strafbepaling :=
  if art161septies_vervuld f then hoogsteTrede
    [(f.gevolgen.dood, art161septies_onder3), (f.gevolgen.ontstaan.levensgevaar, art161septies_onder2),
     (true, art161septies_onder1)]
  else none

/-- **Alleen storen, zonder gevaar, is voor elektriciteit wel en voor telecommunicatie geen opzettelijk misdrijf van deze
titel.** Wie opzettelijk een telefoonnetwerk platlegt zonder gemeen gevaar, valt buiten art. 161sexies; wie dat door
onachtzaamheid doet, valt onder art. 161septies onder 1°. Titel XXVII vult het gat met art. 350c, dat wederrechtelijkheid
eist. -/
theorem telecom_opzetGat (s : Schuld) (h : s ≠ .geen) :
    let f : Aantastingsfeiten := { aantasting := .stoornis, object := { geautomatiseerdOfTelecom := true }, schuld := s
                                   wederrechtelijk := true, gevolgen := { telecommunicatieGestoord := true } }
    (art161sexies_toepasselijk f).isSome = false ∧ (art161septies_toepasselijk f).isSome = (s == .schuld) := by
  cases s <;> first | decide | exact absurd rfl h

/-! ## Art. 162–169: verkeer, scheepvaart en luchtvaart -/

/-- Art. 162 onder 1°: gevaar voor de veiligheid van het verkeer. -/
@[artikel "162"]
def art162_onder1 : Strafbepaling := strafbaar sr!"162" 0 (gevangenisOfBoete (jaar 9) .vijfde) 1
/-- Art. 162 onder 2°: en iemand is gestorven. -/
@[artikel "162"]
def art162_onder2 : Strafbepaling := strafbaar sr!"162" 0 (gevangenisOfBoete (jaar 15) .vijfde) 2

/-- Art. 162: welk onderdeel geldt? -/
@[artikel "162"]
def art162_toepasselijk (f : Aantastingsfeiten) : Option Strafbepaling :=
  (if f.gevolgen.dood then art162_onder2 else art162_onder1).als (art162_vervuld f)

/-- Art. 162a onder 1°: op een luchthaven een luchtvaartuig buiten bedrijf of een voorziening aantasten, of de diensten
verstoren. -/
@[artikel "162a"]
def art162a_onder1 : Strafbepaling := strafbaar sr!"162a" 0 (gevangenisOfBoete (jaar 9) .vijfde) 1
/-- Art. 162a onder 2°: en iemand is gestorven. -/
@[artikel "162a"]
def art162a_onder2 : Strafbepaling := strafbaar sr!"162a" 0 (gevangenisOfBoete (jaar 15) .vijfde) 2

/-- Art. 162a: gevaar voor de veiligheid van de luchtvaart, of gemeen gevaar voor goederen, gebouwen of diensten op de
luchthaven, moet te duchten zijn. -/
@[artikel "162a"]
def art162a_toepasselijk (f : Gevaarsfeit) : Option Strafbepaling :=
  (if f.gevolgen.dood then art162a_onder2 else art162a_onder1).als
    (f.gedraging && f.schuld == .opzet &&
      (f.gevolgen.teDuchten.verkeer || f.gevolgen.teDuchten.gemeenGevaarGoederen || f.gevolgen.teDuchten.gemeenGevaarDiensten))

/-- Art. 163 onder 1°: het verkeer wordt onveilig, door schuld. -/
@[artikel "163"]
def art163_onder1 : Strafbepaling := strafbaar sr!"163" 0 (schuldstraf 1) 1
/-- Art. 163 onder 2°: de dood. -/
@[artikel "163"]
def art163_onder2 : Strafbepaling := strafbaar sr!"163" 0 (schuldstraf 3) 2

/-- Art. 163: welk onderdeel geldt? -/
@[artikel "163"]
def art163_toepasselijk (f : Aantastingsfeiten) : Option Strafbepaling :=
  (if f.gevolgen.dood then art163_onder2 else art163_onder1).als (art163_vervuld f)

/-- Art. 164 lid 1: opzettelijk gevaar voor het spoor- of luchtverkeer. -/
@[artikel "164" 1]
def art164_lid1 : Strafbepaling := strafbaar sr!"164" 1 (gevangenisOfBoete (jaar 15) .vijfde)
/-- Art. 164 lid 2: en iemand is gestorven. -/
@[artikel "164" 2]
def art164_lid2 : Strafbepaling := strafbaar sr!"164" 2 levenslangOfBoete
/-- Art. 165 lid 1: hetzelfde gevaar door schuld. -/
@[artikel "165" 1]
def art165_lid1 : Strafbepaling := strafbaar sr!"165" 1 (schuldstraf 2)
/-- Art. 165 lid 2: en iemand is gestorven. -/
@[artikel "165" 2]
def art165_lid2 : Strafbepaling := strafbaar sr!"165" 2 (schuldstraf 3)

/-- Art. 164 en 165: gevaar voor het verkeer door mechanische kracht over een spoorweg, of voor het luchtverkeer. -/
@[artikel "164" 1, artikel "164" 2, artikel "165" 1, artikel "165" 2]
def art164_165_toepasselijk (gevaarSpoorOfLucht : Bool) (s : Schuld) (dood : Bool) : Option Strafbepaling :=
  match gevaarSpoorOfLucht, s with
  | true, .opzet => some (if dood then art164_lid2 else art164_lid1)
  | true, .schuld => some (if dood then art165_lid2 else art165_lid1)
  | _, _ => none

/-- Art. 166 onder 1°: gevaar voor de scheepvaart of luchtvaart. -/
@[artikel "166"]
def art166_onder1 : Strafbepaling := strafbaar sr!"166" 0 (gevangenisOfBoete (jaar 12) .vijfde) 1
/-- Art. 166 onder 2°: een vaartuig of luchtvaartuig is gezonken, gestrand of verongelukt. -/
@[artikel "166"]
def art166_onder2 : Strafbepaling := strafbaar sr!"166" 0 (gevangenisOfBoete (jaar 15) .vijfde) 2
/-- Art. 166 onder 3°: iemand is gestorven. -/
@[artikel "166"]
def art166_onder3 : Strafbepaling := strafbaar sr!"166" 0 levenslangOfBoete 3
/-- Art. 167 onder 1°: de scheepvaart of luchtvaart wordt onveilig, door schuld. -/
@[artikel "167"]
def art167_onder1 : Strafbepaling := strafbaar sr!"167" 0 (schuldstraf 1) 1
/-- Art. 167 onder 2°: schipbreuk of een vliegongeluk. -/
@[artikel "167"]
def art167_onder2 : Strafbepaling := strafbaar sr!"167" 0 (schuldstraf 2) 2
/-- Art. 167 onder 3°: de dood. -/
@[artikel "167"]
def art167_onder3 : Strafbepaling := strafbaar sr!"167" 0 (schuldstraf 3) 3

/-- Art. 166 en 167: een veiligheidsteken of hulpmiddel vernielen, beschadigen, wegnemen, verplaatsen of uitschakelen, of een
verkeerd teken stellen. -/
@[artikel "166", artikel "167"]
def art166_167_toepasselijk (f : Gevaarsfeit) : Option Strafbepaling :=
  match f.gedraging, f.schuld with
  | true, .opzet =>
    if f.gevolgen.teDuchten.verkeer then
      hoogsteTrede [(f.gevolgen.dood, art166_onder3), (f.gevolgen.schipbreuk, art166_onder2), (true, art166_onder1)]
    else none
  | true, .schuld =>
    hoogsteTrede [(f.gevolgen.dood, art167_onder3), (f.gevolgen.schipbreuk, art167_onder2),
      (f.gevolgen.ontstaan.verkeer, art167_onder1)]
  | _, _ => none

/-- Art. 168 onder 1°: levensgevaar. -/
@[artikel "168"]
def art168_onder1 : Strafbepaling := strafbaar sr!"168" 0 (gevangenisOfBoete (jaar 15) .vijfde) 1
/-- Art. 168 onder 2°: levensgevaar en dood. -/
@[artikel "168"]
def art168_onder2 : Strafbepaling := strafbaar sr!"168" 0 levenslangOfBoete 2
/-- Art. 169 onder 1°: levensgevaar, door schuld. -/
@[artikel "169"]
def art169_onder1 : Strafbepaling := strafbaar sr!"169" 0 (schuldstraf 2) 1
/-- Art. 169 onder 2°: de dood. -/
@[artikel "169"]
def art169_onder2 : Strafbepaling := strafbaar sr!"169" 0 (schuldstraf 3) 2

/-- Art. 168 en 169: een vaartuig, voertuig of luchtvaartuig doen zinken, stranden of verongelukken, of het vernielen,
onbruikbaar maken of beschadigen. Alleen de opzettelijke variant eist wederrechtelijkheid. -/
@[artikel "168", artikel "169"]
def art168_169_toepasselijk (f : Gevaarsfeit) : Option Strafbepaling :=
  match f.gedraging, f.schuld with
  | true, .opzet =>
    if f.wederrechtelijk then
      hoogsteTrede [(f.gevolgen.doodNaLevensgevaar, art168_onder2), (f.gevolgen.teDuchten.levensgevaar, art168_onder1)]
    else none
  | true, .schuld => hoogsteTrede [(f.gevolgen.dood, art169_onder2), (f.gevolgen.ontstaan.levensgevaar, art169_onder1)]
  | _, _ => none

/-! ## Art. 170–171: gebouwen -/

/-- Art. 170 onder 1°: gemeen gevaar voor goederen. -/
@[artikel "170"]
def art170_onder1 : Strafbepaling := strafbaar sr!"170" 0 (gevangenisOfBoete (jaar 12) .vijfde) 1
/-- Art. 170 onder 2°: levensgevaar. -/
@[artikel "170"]
def art170_onder2 : Strafbepaling := strafbaar sr!"170" 0 (gevangenisOfBoete (jaar 15) .vijfde) 2
/-- Art. 170 onder 3°: levensgevaar en dood. -/
@[artikel "170"]
def art170_onder3 : Strafbepaling := strafbaar sr!"170" 0 levenslangOfBoete 3
/-- Art. 171 onder 1°: gemeen gevaar voor goederen, door schuld. -/
@[artikel "171"]
def art171_onder1 : Strafbepaling := strafbaar sr!"171" 0 (schuldstraf 1) 1
/-- Art. 171 onder 2°: levensgevaar. -/
@[artikel "171"]
def art171_onder2 : Strafbepaling := strafbaar sr!"171" 0 (schuldstraf 2) 2
/-- Art. 171 onder 3°: de dood. -/
@[artikel "171"]
def art171_onder3 : Strafbepaling := strafbaar sr!"171" 0 (schuldstraf 3) 3

/-- Art. 170 en 171: een gebouw, getimmerte, installatie ter zee of publiek toegankelijke plaats vernielen of beschadigen. -/
@[artikel "170", artikel "171"]
def art170_171_toepasselijk (f : Gevaarsfeit) : Option Strafbepaling :=
  match f.gedraging, f.schuld with
  | true, .opzet => hoogsteTrede
    [(f.gevolgen.doodNaLevensgevaar, art170_onder3), (f.gevolgen.teDuchten.levensgevaar, art170_onder2),
     (f.gevolgen.teDuchten.gemeenGevaarGoederen, art170_onder1)]
  | true, .schuld => hoogsteTrede
    [(f.gevolgen.dood, art171_onder3), (f.gevolgen.ontstaan.levensgevaar, art171_onder2),
     (f.gevolgen.ontstaan.gemeenGevaarGoederen, art171_onder1)]
  | _, _ => none

/-! ## Art. 172–175: drinkwater, milieu en schadelijke waren -/

/-- Art. 172 lid 1 onder 1°: gevaar voor een ander. -/
@[artikel "172" 1]
def art172_lid1_onder1 : Strafbepaling := strafbaar sr!"172" 1 (gevangenisOfBoete (jaar 12) .vijfde) 1
/-- Art. 172 lid 1 onder 2°: levensgevaar en dood. -/
@[artikel "172" 1]
def art172_lid1_onder2 : Strafbepaling := strafbaar sr!"172" 1 (gevangenisOfBoete (jaar 15) .vijfde) 2
/-- Art. 172 lid 2: een drinkwaterwerk aantasten. -/
@[artikel "172" 2]
def art172_lid2 : Strafbepaling := strafbaar sr!"172" 2 (gevangenisOfBoete (jaar 1) .vierde)
/-- Art. 173 lid 1 onder 1°: gevaar voor de gezondheid of levensgevaar, door schuld. -/
@[artikel "173" 1]
def art173_lid1_onder1 : Strafbepaling := strafbaar sr!"173" 1 (schuldstraf 2) 1
/-- Art. 173 lid 1 onder 2°: levensgevaar en dood. -/
@[artikel "173" 1]
def art173_lid1_onder2 : Strafbepaling := strafbaar sr!"173" 1 (schuldstraf 3) 2
/-- Art. 173 lid 2: een drinkwaterwerk aantasten, door schuld. -/
@[artikel "173" 2]
def art173_lid2 : Strafbepaling := strafbaar sr!"173" 2 (schuldstraf 1)

/-- Lid 1 van art. 172 en 173: een stof in de drinkwatervoorziening of een gezamenlijke waterleiding brengen. Bij opzet telt
ook het belemmeren van aanmaak of toevoer, en volstaat elk gevaar voor een ander. -/
@[artikel "172" 1, artikel "173" 1]
def art172_173_lid1_toepasselijk (stofIngebracht aanmaakOfToevoerBelemmerd wederrechtelijk gevaarVoorAnder : Bool) (s : Schuld)
    (g : Gevolgen) : Option Strafbepaling :=
  match s with
  | .opzet =>
    if (stofIngebracht || aanmaakOfToevoerBelemmerd) && wederrechtelijk then
      hoogsteTrede [(g.doodNaLevensgevaar, art172_lid1_onder2), (gevaarVoorAnder || g.teDuchten.levensgevaar, art172_lid1_onder1)]
    else none
  | .schuld =>
    if stofIngebracht && wederrechtelijk then g.gezondheidstrede art173_lid1_onder1 art173_lid1_onder2 else none
  | .geen => none

/-- Lid 2 van art. 172 en 173: een drinkwaterwerk vernielen, beschadigen, onbruikbaar maken of ontregelen, als daardoor de
openbare drinkwatervoorziening dreigt te worden verhinderd of bemoeilijkt. -/
@[artikel "172" 2, artikel "173" 2]
def art172_173_lid2_toepasselijk (f : Gevaarsfeit) : Option Strafbepaling :=
  match f.gedraging && f.gevolgen.teDuchten.drinkwatervoorziening, f.schuld with
  | true, .opzet => some art172_lid2
  | true, .schuld => some art173_lid2
  | _, _ => none

/-- Art. 173a onder 1°: gevaar voor de openbare gezondheid of levensgevaar. -/
@[artikel "173a"]
def art173a_onder1 : Strafbepaling := strafbaar sr!"173a" 0 (gevangenisOfBoete (jaar 12) .vijfde) 1
/-- Art. 173a onder 2°: levensgevaar en dood. -/
@[artikel "173a"]
def art173a_onder2 : Strafbepaling := strafbaar sr!"173a" 0 (gevangenisOfBoete (jaar 15) .vijfde) 2
/-- Art. 173b onder 1°: hetzelfde, door schuld. -/
@[artikel "173b"]
def art173b_onder1 : Strafbepaling := strafbaar sr!"173b" 0 (schuldstraf 2) 1
/-- Art. 173b onder 2°: levensgevaar en dood, door schuld. -/
@[artikel "173b"]
def art173b_onder2 : Strafbepaling := strafbaar sr!"173b" 0 (schuldstraf 3) 2

/-- Art. 173a en 173b: wederrechtelijk een stof op of in de bodem, in de lucht of in het oppervlaktewater brengen. -/
@[artikel "173a", artikel "173b"]
def art173ab_toepasselijk (f : Gevaarsfeit) : Option Strafbepaling :=
  match f.gedraging && f.wederrechtelijk, f.schuld with
  | true, .opzet => f.gevolgen.gezondheidstrede art173a_onder1 art173a_onder2
  | true, .schuld => f.gevolgen.gezondheidstrede art173b_onder1 art173b_onder2
  | _, _ => none

/-- **Bij straling en milieu is dreigend gevaar door schuld al genoeg.** Art. 158, 161ter, 169 en 171 eisen dat het gevaar
werkelijk ontstaat; art. 161quinquies en 173b dat het "te duchten" is. -/
theorem schuld_teDuchten :
    let g : Gevolgen := { teDuchten := { levensgevaar := true } }
    (art173ab_toepasselijk ⟨true, .schuld, true, g⟩).isSome = true ∧
    (art161quater_toepasselijk ⟨true, .schuld, true, g⟩).isSome = true ∧
    art158_toepasselijk ⟨true, .schuld, g⟩ = none ∧ art168_169_toepasselijk ⟨true, .schuld, true, g⟩ = none ∧
    art170_171_toepasselijk ⟨true, .schuld, true, g⟩ = none := by decide

/-- Art. 174 lid 1: waren leveren waarvan men de schadelijkheid kent en verzwijgt. -/
@[artikel "174" 1]
def art174_lid1 : Strafbepaling := strafbaar sr!"174" 1 (gevangenisOfBoete (jaar 15) .vijfde)
/-- Art. 174 lid 2: en iemand is gestorven. -/
@[artikel "174" 2]
def art174_lid2 : Strafbepaling := strafbaar sr!"174" 2 levenslangOfBoete
/-- Art. 175 lid 1: hetzelfde door schuld. -/
@[artikel "175" 1]
def art175_lid1 : Strafbepaling := strafbaar sr!"175" 1 (schuldstraf 2)
/-- Art. 175 lid 2: en iemand is gestorven. -/
@[artikel "175" 2]
def art175_lid2 : Strafbepaling := strafbaar sr!"175" 2 (schuldstraf 3)

/-- Art. 174 lid 1 en 2: ook te koop aanbieden telt. -/
@[artikel "174" 1, artikel "174" 2]
def art174_toepasselijk (verkochtAangebodenOfGeleverd schadelijk weetDat verzwijgt dood : Bool) : Option Strafbepaling :=
  (if dood then art174_lid2 else art174_lid1).als (verkochtAangebodenOfGeleverd && schadelijk && weetDat && verzwijgt)

/-- Art. 175 lid 1 en 2: alleen aanbieden is niet genoeg, en de verkrijger mag de schadelijkheid niet kennen. -/
@[artikel "175" 1, artikel "175" 2]
def art175_toepasselijk (aanSchuldTeWijten verkochtOfGeleverd schadelijk verkrijgerKentSchadelijkheid dood : Bool) :
    Option Strafbepaling :=
  (if dood then art175_lid2 else art175_lid1).als
    (aanSchuldTeWijten && verkochtOfGeleverd && schadelijk && !verkrijgerKentSchadelijkheid)

/-- **Vergiftigd drinkwater weegt lichter dan vergiftigd brood.** Wie opzettelijk drinkwater vergiftigt waardoor iemand sterft,
riskeert vijftien jaar; wie schadelijke waren verkoopt met hetzelfde gevolg, levenslang. Met een terroristisch oogmerk trekt
art. 176a het verschil recht. -/
theorem art172_lichterDan174 : art172_lid1_onder2.straf.levenslang = false ∧ art174_lid2.straf.levenslang = true ∧
    art172_lid1_onder2.straf.terroristischVerzwaard = art174_lid2.straf := by decide

/-! ## Art. 175a–176c: oorlog en gemeenschappelijke bepalingen -/

/-- Art. 175a onder 1°: gemeen gevaar voor goederen. -/
@[artikel "175a"]
def art175a_onder1 : Strafbepaling := strafbaar sr!"175a" 0 (gevangenisOfBoete (jaar 2) .vijfde) 1
/-- Art. 175a onder 2°: levensgevaar. -/
@[artikel "175a"]
def art175a_onder2 : Strafbepaling := strafbaar sr!"175a" 0 (gevangenisOfBoete (jaar 3) .vijfde) 2
/-- Art. 175a onder 3°: levensgevaar en dood. -/
@[artikel "175a"]
def art175a_onder3 : Strafbepaling := strafbaar sr!"175a" 0 (gevangenisOfBoete (jaar 5) .vijfde) 3
/-- Art. 175b onder 1°: gemeen gevaar voor goederen, door schuld. -/
@[artikel "175b"]
def art175b_onder1 : Strafbepaling := strafbaar sr!"175b" 0 (schuldstraf 1) 1
/-- Art. 175b onder 2°: levensgevaar. -/
@[artikel "175b"]
def art175b_onder2 : Strafbepaling := strafbaar sr!"175b" 0 (schuldstraf 2) 2
/-- Art. 175b onder 3°: de dood. -/
@[artikel "175b"]
def art175b_onder3 : Strafbepaling := strafbaar sr!"175b" 0 (schuldstraf 3) 3

/-- Art. 175a en 175b: in oorlog een bekendgemaakt bevel van art. 7 van de Wet bescherming bevolking overtreden, of een
voorschrift krachtens art. 29 van de Intrekkingswet BB. De eerste wet is bij de tweede ingetrokken; of er nog zulke bevelen
kunnen zijn, is invoer (`gedraging`). -/
@[artikel "175a", artikel "175b"]
def art175ab_toepasselijk (oorlog : Bool) (f : Gevaarsfeit) : Option Strafbepaling :=
  match oorlog && f.gedraging, f.schuld with
  | true, .opzet => hoogsteTrede
    [(f.gevolgen.doodNaLevensgevaar, art175a_onder3), (f.gevolgen.teDuchten.levensgevaar, art175a_onder2),
     (f.gevolgen.teDuchten.gemeenGevaarGoederen, art175a_onder1)]
  | true, .schuld => hoogsteTrede
    [(f.gevolgen.dood, art175b_onder3), (f.gevolgen.ontstaan.levensgevaar, art175b_onder2),
     (f.gevolgen.ontstaan.gemeenGevaarGoederen, art175b_onder1)]
  | _, _ => none

/-- De artikelen die art. 176a noemt. -/
@[artikel "176a"]
def art176a_artikelen : Opsomming :=
  srs!"157, 159, 160, 161, 161bis, 161quater, 161sexies, 162, 162a, 164, 166, 168, 170, 172, 173a, 174"

/-- Art. 176a: de straf bij een terroristisch oogmerk. Waar al levenslang op staat, verandert er niets. -/
@[artikel "176a"]
def art176a (b : Strafbepaling) (o : Oogmerk) : Option Strafbepaling :=
  (strafbaar sr!"176a" 0 b.straf.terroristischVerzwaard).als (o.terroristisch && art176a_artikelen.bevat b.plaats.artikel)

/-- Art. 176b lid 1: samenspanning met terroristisch oogmerk. -/
@[artikel "176b" 1]
def art176b_lid1 : Strafbepaling := strafbaar sr!"176b" 1 (gevangenisOfBoete (jaar 10) .vijfde)
/-- Art. 176b lid 2: de voorbereidingshandelingen van art. 96 lid 2. -/
@[artikel "176b" 2]
def art176b_lid2 : Strafbepaling := strafbaar sr!"176b" 2 art176b_lid1.straf

/-- Art. 176b lid 1: de misdrijven waartoe men kan samenspannen. -/
@[artikel "176b" 1]
def art176b_misdrijven (p : Wetsplaats) : Bool :=
  srs!"157, 161quater, 162, 164, 166, 168, 170, 172, 173a, 174".bevat p.artikel ||
    (srs!"161, 161sexies".bevat p.artikel && (p.onderdeel == 2 || p.onderdeel == 3)) ||
    (p.artikel == sr!"161bis" && (p.onderdeel == 3 || p.onderdeel == 4))

/-- Art. 176 lid 1 en 2 en 176c: de bijkomende straffen van titel VII. Art. 176c lid 2 geeft bij milieuvergiftiging (art. 173a) ontzetting van
ambten, gewapende macht en het raadsmanschap. -/
@[artikel "176" 1, artikel "176" 2, artikel "176c" 1, artikel "176c" 2]
def art176_bijkomend (a : Artikelnr) (inBeroepBegaan terroristisch : Bool) : Bijkomend where
  beroep := inBeroepBegaan && TitelBoek2.VII.artikelen.bevat a
  openbaarmaking := srs!"174, 175".bevat a
  rechten := (if a == sr!"176b" || (terroristisch && srs!"157, 159, 160, 161bis, 161quater, 161sexies, 162, 162a, 164, 166, 168, 170, 172, 173a, 174".bevat a) then [.kiesrecht] else []) ++
    (if a == sr!"173a" then rechten1_2_4 else [])

/-- **Een terroristische aanval op een dijk kost het kiesrecht niet.** Art. 176a verzwaart de straf van art. 161, maar
art. 176c slaat juist dat artikel over. Alle andere artikelen van art. 176a staan er wel in. -/
theorem art176c_mist161 :
    (art176a_artikelen.reeksen.filter fun (a, _) => (art176_bijkomend a false true).rechten.isEmpty) =
      [(sr!"161", sr!"161")] := by decide

/-- **De beroepsontzetting in art. 176c lid 2 is dubbelop.** Sinds 1 januari 2026 noemt dat lid haar voor art. 173a, maar art. 176 lid 1 geeft haar
al bij elk misdrijf van de titel. Nieuw zijn alleen de andere rechten. -/
theorem art176c_lid2_beroepDubbel (t : Bool) : (art176_bijkomend sr!"173a" true t).beroep = (art176_bijkomend sr!"173b" true t).beroep ∧
    (art176_bijkomend sr!"173a" true false).rechten = rechten1_2_4 ∧ (art176_bijkomend sr!"173b" true false).rechten = [] := by
  cases t <;> decide

/-- De strafbepalingen van titel VII. -/
def titelVII : List Strafbepaling :=
  [art157_onder1, art157_onder2, art157_onder3, art158_onder1, art158_onder2, art158_onder3, art159, art160, art161_onder1,
   art161_onder2, art161_onder3, art161bis_onder1, art161bis_onder2, art161bis_onder3, art161bis_onder4, art161ter_onder1,
   art161ter_onder2, art161ter_onder3, art161quater_onder1, art161quater_onder2, art161quinquies_onder1,
   art161quinquies_onder2, art161sexies_onder1, art161sexies_onder2, art161sexies_onder3, art161septies_onder1,
   art161septies_onder2, art161septies_onder3, art162_onder1, art162_onder2, art162a_onder1, art162a_onder2, art163_onder1,
   art163_onder2, art164_lid1, art164_lid2, art165_lid1, art165_lid2, art166_onder1, art166_onder2, art166_onder3,
   art167_onder1, art167_onder2, art167_onder3, art168_onder1, art168_onder2, art169_onder1, art169_onder2, art170_onder1,
   art170_onder2, art170_onder3, art171_onder1, art171_onder2, art171_onder3, art172_lid1_onder1, art172_lid1_onder2,
   art172_lid2, art173_lid1_onder1, art173_lid1_onder2, art173_lid2, art173a_onder1, art173a_onder2, art173b_onder1,
   art173b_onder2, art174_lid1, art174_lid2, art175_lid1, art175_lid2, art175a_onder1, art175a_onder2, art175a_onder3,
   art175b_onder1, art175b_onder2, art175b_onder3, art176b_lid1, art176b_lid2]

/-- **De lijst van art. 83 is precies de lijst van levenslange straffen in titel VII.** De onderdelen die art. 83 onder 1° noemt,
zijn die waarop al levenslang staat. De rest wordt terroristisch via art. 176a (art. 83 onder 2°). Zo valt niets tussen de
twee door. -/
theorem titelVII_art83 : titelVII.all (fun b => art83_1 b.plaats == b.straf.levenslang) = true := by decide

/-- Een stroomstoring zonder gevaar: een jaar wordt met terroristisch oogmerk anderhalf jaar. -/
example : art161bis_onder1.straf.terroristischVerzwaard.gevangenisstraf = some (.tijdelijk (maand 18)) := by decide

end Wetgeving.WetboekVanStrafrecht
