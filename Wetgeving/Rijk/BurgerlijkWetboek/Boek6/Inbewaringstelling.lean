import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Schuldeisersverzuim
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.WettelijkeRente

/-!
# Burgerlijk Wetboek Boek 6: aanwijzing, bewaring en derden bij schuldeisersverzuim

Bron: BWBR0005289, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005289/2026-12-09>
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Art. 6:65: de schuldenaar die een passende soortzaak heeft aangewezen en dat heeft
meegedeeld, hoeft tijdens het verzuim alleen die zaak af te leveren. Hij mag nog steeds
een andere zaak afleveren die ook aan de verbintenis beantwoordt. De uitkomst geeft
achtereenvolgens de plicht om een andere passende zaak af te leveren en de bevoegdheid daartoe. -/
@[artikel "6:65"]
def Schuldeisersverzuim.andereSoortzaak (s : Schuldeisersverzuim) (d : Dag)
    (passendeZaakAangewezen verwittigd andereZaakPast : Bool) : Bool × Bool :=
  (andereZaakPast && !(passendeZaakAangewezen && verwittigd && s.op d), andereZaakPast)

/-- De aanwijzing beperkt de afleveringsplicht pas na kennisgeving en laat de
bevoegdheid tot aflevering van een andere passende zaak intact. -/
theorem art6_65_aanwijzing (s : Schuldeisersverzuim) (d : Dag) (h : s.op d = true) :
    s.andereSoortzaak d true true true = (false, true) ∧
    s.andereSoortzaak d true false true = (true, true) ∧
    s.andereSoortzaak d true true false = (false, false) := by
  simp [Schuldeisersverzuim.andereSoortzaak, h]

/-- Art. 6:66 en 6:67: geld in wettelijke consignatie, of een zaak bij een bewaarder die
ter plaatse van aflevering beroepsmatig zulke zaken bewaart. -/
@[artikel "6:66", artikel "6:67"]
inductive Bewaarwijze where
  | geldsom (wettelijkGeconsigneerd : Bool)
  | zaak (beroepsbewaarderVoorDezeSoort terPlaatseVanAflevering : Bool)

/-- Art. 6:67: de gevolgde wijze van bewaring moet passen bij de prestatie. -/
@[artikel "6:67"]
def Bewaarwijze.geldig : Bewaarwijze → Bool
  | .geldsom geconsigneerd => geconsigneerd
  | .zaak beroepsbewaarder terPlaatse => beroepsbewaarder && terPlaatse

/-- Art. 6:66 en 6:67: tijdens schuldeisersverzuim mag de schuldenaar de zaak of
geldsom ten behoeve van de schuldeiser op de voorgeschreven wijze in bewaring stellen. -/
@[artikel "6:66", artikel "6:67"]
def Bewaarwijze.magInBewaring (b : Bewaarwijze) (s : Schuldeisersverzuim) (d : Dag) : Bool :=
  s.op d && b.geldig

/-- Art. 6:68: over een geldsom in geldige bewaring loopt ten laste van de schuldenaar
geen rente. Het tijdvak van de berekening valt binnen het tijdvak van bewaring. -/
@[artikel "6:68"]
def Bewaarwijze.rente (b : Bewaarwijze) (voet : Dag → Nat) (hoofdsom : Nat) (van tot : Dag) : Nat :=
  match b with
  | .geldsom true => 0
  | _ => art6_119_rente voet hoofdsom van tot

/-- Art. 6:69: zolang een geldige bewaring duurt, kan de schuldeiser alleen door
aanvaarding zijn verzuim zuiveren. Tot dan mag de bewaargever terugnemen. -/
@[artikel "6:69" 1, artikel "6:69" 2]
def Bewaarwijze.zuiveringEnTerugname (b : Bewaarwijze) (aanvaard : Bool) : Bool × Bool :=
  (b.geldig && aanvaard, b.geldig && !aanvaard)

/-- Geldige consignatie stopt de rente en geeft de bewaargever tot aanvaarding
het recht om terug te nemen. Een storting buiten de wettelijke consignatie doet dat niet. -/
theorem art6_68_en_69_consignatie (v : Dag → Nat) (h : Nat) (van tot : Dag) :
    (Bewaarwijze.geldsom true).rente v h van tot = 0 ∧
    (Bewaarwijze.geldsom false).rente v h van tot = art6_119_rente v h van tot ∧
    (Bewaarwijze.geldsom true).zuiveringEnTerugname false = (false, true) ∧
    (Bewaarwijze.geldsom true).zuiveringEnTerugname true = (true, false) ∧
    (Bewaarwijze.geldsom false).zuiveringEnTerugname false = (false, false) := by
  simp [Bewaarwijze.rente, Bewaarwijze.zuiveringEnTerugname, Bewaarwijze.geldig]

/-- Art. 6:70: rekening tussen schuldeiser, bewaargever en bewaarder, in centen. Het
eerste bedrag is de terugbetaling aan de bewaargever, het tweede de vordering die
door die betaling op de bewaarder overgaat. -/
@[artikel "6:70"]
def art6_70_afrekening (afgegeven : Bool) (kosten doorSchuldeiser doorBewaargever : Nat) : Bool × Nat × Nat :=
  (decide (kosten ≤ doorSchuldeiser),
    if afgegeven then (doorBewaargever, min doorBewaargever (kosten - doorSchuldeiser)) else (0, 0))

/-- Een te vroege afgifte heft de verplichting tot terugbetaling niet op. Pas na afgifte
en terugbetaling verhaalt de bewaarder het tekort, tot het terugbetaalde bedrag. -/
theorem art6_70_teVroegeAfgifte :
    art6_70_afrekening false 500 350 200 = (false, 0, 0) ∧
    art6_70_afrekening true 500 350 200 = (false, 200, 150) ∧
    art6_70_afrekening true 500 500 200 = (true, 200, 0) := by decide

/-- Art. 6:71: wanneer de rechtsvordering tegen de schuldenaar uiterlijk verjaart.
De vorderingen worden ingevoerd met hun toepasselijke termijnen uit Boek 3. -/
@[artikel "6:71"]
def art6_71_laatsteDag (tegenSchuldenaar uitlevering : Vordering) : Option Dag :=
  eerste tegenSchuldenaar.laatsteDag uitlevering.laatsteDag

/-- Als een vordering tot uitlevering eerder verjaart dan de vordering tot nakoming
uit de overeenkomst, is ook die laatste uiterlijk op de eerste datum verjaard. -/
theorem art6_71_uitlevering (opeisbaar : Dag) (uitlevering : Vordering) (dag : Dag)
    (h : uitlevering.laatsteDag = some dag) (eerder : dag ≤ Kalender.jarenLater opeisbaar 5) :
    art6_71_laatsteDag (.nakomingOvereenkomst opeisbaar) uitlevering = some dag := by
  rw [art6_71_laatsteDag, (art3_324_vonnis opeisbaar).1, h]
  simp [eerste, Nat.min_eq_right eerder]

/-- Art. 6:72: de gevolgen van het schuldeisersverzuim werken voor iedere schuldenaar
die hoofdelijk tot deze verbintenis verbonden is. -/
@[artikel "6:72"]
def Schuldeisersverzuim.laatExecutieToeBijHoofdelijkheid (s : Schuldeisersverzuim)
    (d : Dag) (hoofdelijkVerbonden overigensBevoegd : Bool) : Bool :=
  if hoofdelijkVerbonden then s.laatExecutieToe d overigensBevoegd else overigensBevoegd

/-- Het executiebeletsel uit art. 6:62 kan niet worden omzeild door een andere
hoofdelijk verbonden schuldenaar aan te spreken. -/
theorem art6_72_hoofdelijkeSchuldenaren (s : Schuldeisersverzuim) (d : Dag) (h : s.op d = true) :
    s.laatExecutieToeBijHoofdelijkheid d true true = s.laatExecutieToe d true ∧
    s.laatExecutieToeBijHoofdelijkheid d true true = false ∧
    s.laatExecutieToeBijHoofdelijkheid d false true = true := by
  simp [Schuldeisersverzuim.laatExecutieToeBijHoofdelijkheid, Schuldeisersverzuim.laatExecutieToe, h]

/-- Art. 6:73: de opgesomde gevolgen van schuldeisersverzuim gelden ook voor een derde
die een passende prestatie aanbood en bij voldoening een gerechtvaardigd belang had,
als de schuldeiser diens aanbod weigerde. -/
@[artikel "6:73"]
def art6_73_overeenkomstig (geweigerd beantwoordt gerechtvaardigdBelang : Bool) (artikelnummer : Nat) : Bool :=
  geweigerd && beantwoordt && gerechtvaardigdBelang && ([60, 62, 63, 66, 67, 68, 69, 70] : List Nat).contains artikelnummer

/-- Art. 6:73 met 6:66 en 6:67: de derde kan bij weigering van een passend aanbod
de zaak of geldsom op de voorgeschreven wijze in bewaring stellen. -/
@[artikel "6:73", artikel "6:66", artikel "6:67"]
def Bewaarwijze.derdeMagInBewaring (b : Bewaarwijze) (geweigerd beantwoordt gerechtvaardigdBelang : Bool) : Bool :=
  art6_73_overeenkomstig geweigerd beantwoordt gerechtvaardigdBelang 66 && b.geldig

/-- De geweigerde derde kan consigneren als hij daar belang bij had en het aanbod
voldeed. De speciale verjaringsgrens van art. 6:71 is voor hem niet van toepassing. -/
theorem art6_73_derde :
    (Bewaarwijze.geldsom true).derdeMagInBewaring true true true = true ∧
    (Bewaarwijze.geldsom true).derdeMagInBewaring true false true = false ∧
    (Bewaarwijze.geldsom true).derdeMagInBewaring true true false = false ∧
    (Bewaarwijze.geldsom false).derdeMagInBewaring true true true = false ∧
    art6_73_overeenkomstig true true true 71 = false := by decide

/-- Art. 6:63 met 6:66 en 6:67: alleen een wettige bewaring telt als bewaarpost mee.
Andere verzuimskosten kunnen ook zonder een geldige bewaring voor vergoeding in aanmerking komen. -/
@[artikel "6:63"]
def Bewaarwijze.kostenBijVerzuim (b : Bewaarwijze) (s : Schuldeisersverzuim) (inBewaringOp : Dag)
    (aanbodskosten bewaarkosten overigeDoorVerzuim redelijk : Nat) : Nat :=
  s.kostenvergoeding aanbodskosten (if b.magInBewaring s inBewaringOp then bewaarkosten else 0)
    overigeDoorVerzuim redelijk

/-- Een zaak bij een bewaarder buiten de plaats van aflevering levert geen vergoeding
op als wettelijke bewaring. De kosten van het aanbod blijven meetellen. -/
theorem art6_63_bewaarkosten :
    let s : Schuldeisersverzuim := { grond := .verhindering true true, van := 1 }
    (Bewaarwijze.zaak true false).kostenBijVerzuim s 1 50 100 0 200 = 50 ∧
    (Bewaarwijze.zaak true true).kostenBijVerzuim s 1 50 100 0 200 = 150 := by decide

end Wetgeving.BurgerlijkWetboek
