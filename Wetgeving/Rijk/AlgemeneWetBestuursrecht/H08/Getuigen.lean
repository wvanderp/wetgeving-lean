import Basis.Verwijzing

/-!
# Awb, afdeling 8.1.6: getuigen, deskundigen en tolken

Bron: BWBR0005537, toestand 2026-12-17. Art. 8:33–8:36.
<https://wetten.overheid.nl/BWBR0005537/2026-12-17>
-/

namespace Wetgeving.Awb

/-- Wie de bestuursrechter bij het onderzoek inschakelt (art. 8:33–8:35). -/
@[artikel "8:33", artikel "8:34", artikel "8:35"]
inductive Procesdeelnemer where
  | getuige | deskundige | tolk
  deriving DecidableEq, Repr

/-- Een opgeroepen getuige, deskundige of tolk. -/
@[artikel "8:33" 1, artikel "8:34" 1, artikel "8:35" 1]
structure Opgeroepene where
  rol : Procesdeelnemer
  opgeroepen : Bool
  /-- Een deskundige of tolk heeft zijn benoeming aanvaard. -/
  benoemingAanvaard : Bool := false
  /-- Er geldt een verschoningsrecht (art. 165 lid 2 en 3 Rv), dat ook voor deskundigen in art. 8:34 lid 2 staat. -/
  verschoningsrecht : Bool := false
  deriving DecidableEq, Repr

/-- Art. 8:33 lid 1, 8:35 lid 1 en 8:60 lid 2: moet hij verschijnen? Een getuige altijd. Een tolk of deskundige als hij
de benoeming heeft aanvaard. -/
@[artikel "8:33" 1, artikel "8:35" 1, artikel "8:60" 2]
def Opgeroepene.moetVerschijnen (o : Opgeroepene) : Bool :=
  o.opgeroepen && (o.rol == .getuige || o.benoemingAanvaard)

/-- Art. 8:33 lid 1 en 3, 8:34 en 8:35 lid 1: moet hij getuigen of de opdracht uitvoeren? Voor een getuige geldt een
verschoningsrecht; voor een deskundige deels ook. Wie een opdracht heeft aanvaard, vervult haar onpartijdig en naar
beste weten. -/
@[artikel "8:33" 1, artikel "8:33" 3, artikel "8:34" 1, artikel "8:34" 2, artikel "8:35" 1]
def Opgeroepene.moetMeewerken (o : Opgeroepene) : Bool :=
  match o.rol with
  | .getuige => o.opgeroepen && !o.verschoningsrecht
  | .deskundige => o.benoemingAanvaard && !o.verschoningsrecht
  | .tolk => o.opgeroepen && o.benoemingAanvaard

vereist WetboekVanBurgerlijkeRechtsvordering art "165" voor Opgeroepene
  omdat "art. 8:33 lid 3 en 8:34 lid 2: verschoningsrecht"
vereist WetboekVanBurgerlijkeRechtsvordering art "172" voor Opgeroepene.moetVerschijnen
  omdat "art. 8:33 lid 3, 8:35 lid 1 en 8:60 lid 2: niet verschijnen"
vereist WetboekVanBurgerlijkeRechtsvordering art "173" voor Opgeroepene.moetMeewerken
  omdat "art. 8:33 lid 3: dwang tegen een getuige"
vereist WetboekVanBurgerlijkeRechtsvordering art "174" voor Opgeroepene.moetVerschijnen omdat "art. 8:33 lid 3"
vereist WetboekVanBurgerlijkeRechtsvordering art "175" voor Opgeroepene.moetVerschijnen omdat "art. 8:33 lid 3"
vereist WetboekVanBurgerlijkeRechtsvordering art "176" voor Opgeroepene.moetVerschijnen omdat "art. 8:33 lid 3"
vereist WetboekVanBurgerlijkeRechtsvordering art "178" voor Opgeroepene.moetMeewerken
  omdat "art. 8:33 lid 3, 8:35 lid 1 en 8:60 lid 2"

/-- De oproeping van een getuige, tolk of deskundige (art. 8:33 lid 2, 8:35 lid 2 en 8:60 lid 2). -/
@[artikel "8:33" 2, artikel "8:35" 2, artikel "8:60" 2]
structure Oproeping where
  plaatsEnTijdstip : Bool
  gevolgenNietVerschijnen : Bool
  /-- Getuige: de feiten waarover wordt gehoord. Deskundige op de zitting: de opdracht. -/
  feitenOfOpdracht : Bool := false
  deriving DecidableEq, Repr

/-- De oproeping is volledig. Bij een tolk hoeven geen feiten of opdracht te worden genoemd. -/
@[artikel "8:33" 2, artikel "8:35" 2, artikel "8:60" 2]
def Oproeping.volledig (o : Oproeping) (rol : Procesdeelnemer) : Bool :=
  o.plaatsEnTijdstip && o.gevolgenNietVerschijnen && (rol == .tolk || o.feitenOfOpdracht)

/-- Art. 8:33 lid 4: de rechter kan bepalen dat getuigen pas na eed of belofte worden gehoord. -/
@[artikel "8:33" 4]
def art8_33_lid4_magHoren (eedOfBelofteBepaald afgelegd : Bool) : Bool := !eedOfBelofteBepaald || afgelegd

vereist WetboekVanBurgerlijkeRechtsvordering art "177" voor art8_33_lid4_magHoren
  omdat "art. 8:33 lid 3 verklaart alleen lid 1 van toepassing, over de persoon van de getuige, en niet de eed"

/-- Wie een getuige, deskundige of tolk betaalt (art. 8:36). -/
@[artikel "8:36"]
inductive Vergoedingsplichtige where
  | rijk
  | partij
  deriving DecidableEq, Repr

/-- Art. 8:36: het Rijk betaalt wie de rechter opriep of benoemde. Wie door een partij is meegebracht of opgeroepen, of
voor haar een verslag schreef, krijgt zijn vergoeding van die partij; dat geldt niet voor een tolk. -/
@[artikel "8:36" 1, artikel "8:36" 2]
def art8_36_vergoeding (rol : Procesdeelnemer) (doorRechter doorPartij : Bool) : Option Vergoedingsplichtige :=
  if doorRechter then some .rijk else if doorPartij && rol != .tolk then some .partij else none

vereist WetTarievenInStrafzaken voor art8_36_vergoeding omdat "de hoogte van de vergoeding"

end Wetgeving.Awb
