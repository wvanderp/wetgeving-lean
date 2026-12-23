import Basis.Verwijzing
import Wetgeving.Rijk.Vreemdelingenwet2000.H03.Verblijf

/-!
# Besluit uitvoering Wav 2022, art. 2.1: kennismigrant, en de feiten voor alle categorieën

Bron: BWBR0046078, toestand 1 januari 2024 uit de BWB-repository, geldend op 9 februari 2024.
<https://wetten.overheid.nl/BWBR0046078/2024-02-09>

Uitgewerkt zijn de categorieën die van de verblijfstitel afhangen en die in een openbare inrichting
of seksbedrijf kunnen voorkomen. De categorieën voor bijzondere werkzaamheden (de rest van hoofdstuk
2 en hoofdstukken 3–5) zijn één feit, `andereCategorie`.
-/

namespace Wetgeving.BesluitUitvoeringWav2022

open Wetgeving.Vreemdelingenwet2000

/-- Feiten over de arbeid en de vreemdeling. -/
structure Categoriefeiten where
  /-- Art. 8.1: geheel of ten dele seksuele handelingen met of voor derden. -/
  seksueleHandelingen : Bool := false
  /-- Art. 2.1 lid 1 a, lid 2 en 6: looneis, erkende referent en marktconform loon zijn vervuld. -/
  voldoetAanKennismigrantEisen : Bool := false
  /-- Art. 2.1 lid 4 a en b: betaald voetbal of geestelijke. -/
  beroepsvoetballerOfGeestelijke : Bool := false
  /-- Art. 6.3 of 6.4: geldige sticker in het paspoort met de daar genoemde aantekening, en aan de
  overige voorwaarden is voldaan. -/
  geldigeSticker : Bool := false
  /-- Art. 6.5 lid 1: valt onder art. 3.1a lid 1 a–e Vreemdelingenbesluit 2000 (tijdelijke
  bescherming). -/
  tijdelijkeBescherming : Bool := false
  arbeidsovereenkomst : Bool := false
  /-- Art. 6.5 lid 2: de ministeriële regeling laat dit ook als zelfstandige toe. -/
  tijdelijkeBeschermingZelfstandigeToegestaan : Bool := false
  /-- Art. 7.8 en 7.9: vrijwilligerswerk of arbeid bij een strafrechtelijke veroordeling. -/
  vrijwilligOfStrafrechtelijk : Bool := false
  /-- Een andere categorie van hoofdstukken 2–5, met al haar voorwaarden. -/
  andereCategorie : Bool := false
  deriving DecidableEq, Repr

/-- Heeft de vreemdeling op dag `d` een geldige vergunning waarvoor `p` geldt? -/
def heeft (v : Verblijf) (d : Dag) (p : Vergunningsoort → Bool) : Bool :=
  v.vergunningen.any fun x => x.geldtOp d && p x.soort

/-- Art. 2.1 lid 1 a, 2, 4 en 6: kennismigrant. -/
@[artikel "2.1" 1]
def art2_1_kennismigrant (v : Verblijf) (d : Dag) (f : Categoriefeiten) : Bool :=
  heeft v d (· == .regulierBepaald .kennismigrant) && f.voldoetAanKennismigrantEisen &&
    !f.beroepsvoetballerOfGeestelijke && !f.seksueleHandelingen

end Wetgeving.BesluitUitvoeringWav2022
